import Lean.Meta.Tactic
import Lean.Meta.Tactic.Generalize
import Lean.Meta.Tactic.Injection
import Lean.Elab.Command

/-! ## Mutual induction

Improved mutual induction tactic for mutual inductive families.

Supports:
- Shallow top-level conjunction splitting (`whnfR`, preserving nested `∧` inside motives).
- Single-goal mode (`mutual_induction Foo [generalizing x y ...]`) preserving unrelated open goals.
- Multi-goal mode (`mutual_induction Foo * [generalizing x y ...]`) consuming all open goals.
- Automatic abstraction and reverting of non-variable and duplicate indices (without spurious
  equalities on already-distinct variable indices, falling back to `generalizeIndices` for
  dependent major premises).
- Finding the inductive premise either in the goal telescope or in the local context.
- Auto-closing omitted `Prop` motives with `True` and `Sort u` motives with `PUnit.{u}`, and
  auto-solving minor goals whose body is `True` or `PUnit`.
- Auto-closing minor goals made impossible by contradictory constructor equations introduced
  during index abstraction (via `injection`).
- Declaring multiple mutually proved theorems at once via `mutual_theorems`.
- Exact recursor level, parameter, motive-order, and minor-goal-tag preservation (compatible with
  `grind_cases`). -/

namespace SynthLean
open Lean Elab Meta Tactic Command

/-- Split top-level conjunctions (`∧`) using `whnfR` only, without descending under `∀`. -/
partial def splitConjunctions (mvarId : MVarId) (type : Expr) : MetaM (List MVarId) := do
  let type ← whnfR (← instantiateExprMVars type)
  let_expr And P Q := type | return [mvarId]
  let pfP ← mkFreshExprMVar P (kind := .synthetic)
  let pfQ ← mkFreshExprMVar Q (kind := .synthetic)
  let pf ← mkAppM ``And.intro #[pfP, pfQ]
  mvarId.assign pf
  let left ← splitConjunctions pfP.mvarId! P
  let right ← splitConjunctions pfQ.mvarId! Q
  return left ++ right

/-- Metadata and fresh metavariables instantiated once for a mutual inductive family. -/
private structure MutualFamily where
  anchorName : Name
  indVal : InductiveVal
  recInfo : RecursorVal
  levels : Array Level
  paramMVars : Array Expr
  motiveMVars : Array Expr
  typeToMotive : Std.HashMap Name MVarId
  minorsType : Expr

/-- Look up the `InductiveVal` of a mutual inductive type without creating metavariables. -/
private def lookupMutualInductive (A : Ident) : MetaM (Name × InductiveVal) := do
  let nmA ← realizeGlobalConstNoOverloadWithInfo A
  let .inductInfo iA ← getConstInfo nmA
    | throwErrorAt A "mutual_induction: expected the name of an inductive type"
  if iA.all.length < 2 then
    throwErrorAt A "mutual_induction: expected the name of a mutual inductive type"
  return (nmA, iA)

/-- Instantiate the recursor of the mutual inductive family `(nmA, iA)`, mapping each type name
in the family to its motive metavariable by inspecting the motive's major premise. -/
private def initMutualFamily (nmA : Name) (iA : InductiveVal) : MetaM MutualFamily := do
  let .recInfo iRec ← getConstInfo (mkRecName iA.all[0]!)
    | throwError "mutual_induction: missing recursor for '{iA.all[0]!}'"
  if iRec.numMotives != iA.all.length then
    throwError "mutual_induction: unsupported recursor with {iRec.numMotives} motives for \
      {iA.all.length} mutual inductive types (nested inductives are not supported)"
  let lvls ← mkFreshLevelMVars iRec.levelParams.length
  let tp := iRec.type.instantiateLevelParams iRec.levelParams lvls
  let (paramMVars, _, tp) ← forallMetaBoundedTelescope tp iRec.numParams
  let (motiveMVars, _, minorsType) ← forallMetaBoundedTelescope tp iRec.numMotives
  let mut typeToMotive : Std.HashMap Name MVarId := {}
  for m in motiveMVars do
    let mTp ← m.mvarId!.getType
    let nm ← forallTelescopeReducing mTp fun xs _ => do
      if xs.isEmpty then
        throwError "mutual_induction: recursor motive has no arguments:{indentExpr mTp}"
      let majorTp ← whnfR (← inferType xs.back!)
      let some nm := majorTp.getAppFn.constName?
        | throwError "mutual_induction: recursor motive major premise is not a constant \
            application:{indentExpr majorTp}"
      return nm
    if !iA.all.contains nm then
      throwError "mutual_induction: recursor motive target '{nm}' is not in mutual family \
        {iA.all}"
    if typeToMotive.contains nm then
      throwError "mutual_induction: duplicate recursor motive for '{nm}'"
    typeToMotive := typeToMotive.insert nm m.mvarId!
  if typeToMotive.size != iA.all.length then
    throwError "mutual_induction: could not match all motives for mutual family {iA.all}"
  return {
    anchorName := nmA
    indVal := iA
    recInfo := iRec
    levels := lvls.toArray
    paramMVars
    motiveMVars
    typeToMotive
    minorsType
  }

/-- Check whether `tp` (after `whnfR`) is headed by a member of `familyNames`. -/
private def matchFamilyHead? (familyNames : List Name) (tp : Expr) : MetaM (Option Name) := do
  let tp ← whnfR (← instantiateMVars tp)
  let some nm := tp.getAppFn.constName? | return none
  if familyNames.contains nm then return some nm else return none

/-- Find the index of the first `∀`-binder in `tp` whose type (after `whnfR`) is headed by a
member of `familyNames`. Steps through `.letE` binders without zeta-reducing them so the binder
count matches `MVarId.introNP` step-for-step. -/
private partial def findPremiseBinder? (familyNames : List Name) (tp : Expr) (idx : Nat := 0) :
    MetaM (Option (Nat × Name)) := do
  let tp ← instantiateMVars tp
  match tp with
  | .mdata _ b =>
    findPremiseBinder? familyNames b idx
  | .forallE _ dom body _ =>
    if let some nm ← matchFamilyHead? familyNames dom then
      return some (idx, nm)
    withLocalDeclD `_ dom fun x =>
      findPremiseBinder? familyNames (body.instantiate1 x) (idx + 1)
  | .letE n ty val body nondep =>
    withLetDecl n ty val (nondep := nondep) fun x =>
      findPremiseBinder? familyNames (body.instantiate1 x) (idx + 1)
  | _ =>
    let tp' ← whnfR tp
    if tp' == tp then
      return none
    else
      findPremiseBinder? familyNames tp' idx

/-- Locate the premise belonging to `familyNames` in goal `g`, either by introducing binders up to
the first matching premise in the target or by picking the most recent matching non-implementation-
detail hypothesis in the local context (preferring non-`let` hypotheses). Returns
`(typeName, premiseFVar, updatedGoal, introducedFVars)`. -/
private def findPremise (anchorName : Name) (familyNames : List Name) (g : MVarId) :
    MetaM (Name × FVarId × MVarId × Array FVarId) := do
  let target ← g.withContext g.getType
  if let some (k, nm) ← g.withContext (findPremiseBinder? familyNames target) then
    let (introIds, g') ← g.introNP (k + 1)
    let some hId := introIds.back?
      | throwError "mutual_induction: failed to introduce premise for '{anchorName}'"
    let matched? ← g'.withContext do
      matchFamilyHead? familyNames (← hId.getType)
    if matched? != some nm then
      throwError "mutual_induction: introduced premise did not match '{nm}'{indentD g'}"
    return (nm, hId, g', introIds)
  let found? ← g.withContext do
    let lctx ← getLCtx
    let mut bestNonLet : Option (Name × FVarId) := none
    let mut bestLet : Option (Name × FVarId) := none
    for decl in lctx do
      if decl.isImplementationDetail then continue
      if let some nm ← matchFamilyHead? familyNames decl.type then
        if decl.isLet then
          bestLet := some (nm, decl.fvarId)
        else
          bestNonLet := some (nm, decl.fvarId)
    return bestNonLet.orElse (fun _ => bestLet)
  if let some (nm, hId) := found? then
    return (nm, hId, g, #[])
  throwError "mutual_induction: goal has no premise in family '{anchorName}'{indentD g}"

/-- Collect all free variables occurring in an array of parameter expressions. -/
private def collectParamFVars (params : Array Expr) : FVarIdSet :=
  params.foldl (init := {}) fun acc p =>
    (Lean.collectFVars {} p).fvarSet.foldl (init := acc) fun s fv => s.insert fv

/-- Collect all free variables occurring in `params` together with their transitive local-context
dependencies (types and `let`-values). -/
private def collectParamDeps (params : Array Expr) : MetaM FVarIdSet := do
  let lctx ← getLCtx
  let initial := collectParamFVars params
  let mut visited : FVarIdSet := {}
  let mut stack : List FVarId := initial.toList
  while !stack.isEmpty do
    let fv :: rest := stack | break
    stack := rest
    if visited.contains fv then continue
    visited := visited.insert fv
    if let some decl := lctx.find? fv then
      let typeDeps := (Lean.collectFVars {} decl.type).fvarSet
      for d in typeDeps do
        if !visited.contains d then stack := d :: stack
      if let some val := decl.value? then
        let valDeps := (Lean.collectFVars {} val).fvarSet
        for d in valDeps do
          if !visited.contains d then stack := d :: stack
  return visited

/-- Split a family application type into `(head, params, indices)` and identify index positions
that are non-variable expressions, `let`-bound variables, duplicates of earlier indices, or
mentioned in params. -/
private def analyzeIndices (hTp : Expr) (paramCount : Nat) :
    MetaM (Expr × Array Expr × Array Expr × Array Nat) := do
  let hTp ← whnfR (← instantiateMVars hTp)
  let args := hTp.getAppArgs
  if args.size < paramCount then
    throwError "mutual_induction: premise type has fewer arguments than parameters:{indentExpr hTp}"
  let params := args[:paramCount].toArray
  let indices := args[paramCount:].toArray
  let paramFVars ← collectParamDeps params
  let mut seenFVars : FVarIdSet := {}
  let mut badPos : Array Nat := #[]
  for i in [:indices.size] do
    let e := indices[i]!
    if e.isFVar && !seenFVars.contains e.fvarId! && !paramFVars.contains e.fvarId! then
      let decl ← e.fvarId!.getDecl
      if !decl.isLet then
        seenFVars := seenFVars.insert e.fvarId!
      else
        badPos := badPos.push i
    else
      badPos := badPos.push i
  return (hTp.getAppFn, params, indices, badPos)

/-- Abstract non-variable or duplicate indices of `hId` by introducing fresh index variables and
equality hypotheses, keeping already-distinct variable indices untouched. Falls back to
`Lean.Meta.generalizeIndices` when the major premise occurs in the goal target or when index
types are dependent. -/
private def abstractNonVarIndices (g : MVarId) (hId : FVarId) (paramCount : Nat) :
    MetaM (MVarId × Array FVarId × FVarId × Bool) := do
  let (needsFallback, fastResult?) ← g.withContext do
    let (_, _, indices, badPos) ← analyzeIndices (← hId.getType) paramCount
    if badPos.isEmpty then
      return (false, some (g, indices.map (·.fvarId!), hId, false))
    let target ← instantiateMVars (← g.getType)
    if target.containsFVar hId then
      return (true, none)
    return (false, none)
  if let some res := fastResult? then
    return res
  if needsFallback then
    let res ← Lean.Meta.generalizeIndices g hId
    return (res.mvarId, res.indicesFVarIds, res.fvarId, true)
  -- Clean non-dependent path: generalize only non-variable or duplicate indices (no HEq).
  let saved ← saveState
  try
    let result ← g.withContext do
      let (fn, params, indices, badPos) ← analyzeIndices (← hId.getType) paramCount
      let badExprs := badPos.map (indices[·]!)
      let badDecls ← badPos.mapM fun i => do
        let nm ← mkFreshUserName `x
        let ty ← inferType indices[i]!
        pure (nm, fun _ => pure ty)
      let target ← instantiateMVars (← g.getType)
      let hName ← hId.getUserName
      let (newGoalType, rfls) ← withLocalDeclsD badDecls fun badVars => do
        let mut newIndices := indices
        for k in [:badPos.size] do
          newIndices := newIndices.set! badPos[k]! badVars[k]!
        let newHTp := mkAppN fn (params ++ newIndices)
        unless ← isTypeCorrect newHTp do
          throwError "dependent index"
        let mut eqDecls : Array (Name × (Array Expr → MetaM Expr)) := #[]
        for k in [:badPos.size] do
          let eqName ← mkFreshUserName `eq
          let eqTy ← mkEq badVars[k]! badExprs[k]!
          eqDecls := eqDecls.push (eqName, fun _ => pure eqTy)
        let body ← withLocalDeclsD eqDecls fun eqVars =>
          mkForallFVars eqVars target
        let newGoalType ← withLocalDeclD hName newHTp fun hVar =>
          mkForallFVars (badVars ++ #[hVar]) body
        unless ← isTypeCorrect newGoalType do
          throwError "dependent goal"
        let rfls ← badExprs.mapM mkEqRefl
        return (newGoalType, rfls)
      let gNew ← mkFreshExprSyntheticOpaqueMVar newGoalType (← g.getTag)
      let pf := mkAppN gNew (badExprs ++ #[mkFVar hId] ++ rfls)
      g.assign pf
      let (introduced, gIntros) ← gNew.mvarId!.introNP (badPos.size + 1)
      let gIntros ← gIntros.tryClear hId
      let mut newIdxFVars : Array FVarId := indices.map fun e =>
        if e.isFVar then e.fvarId! else hId
      for k in [:badPos.size] do
        newIdxFVars := newIdxFVars.set! badPos[k]! introduced[k]!
      let newHId := introduced.back!
      return (gIntros, newIdxFVars, newHId, true)
    return result
  catch _ =>
    restoreState saved
    let res ← Lean.Meta.generalizeIndices g hId
    return (res.mvarId, res.indicesFVarIds, res.fvarId, true)

/-- Like `forallBoundedTelescope`, but also steps through `Expr.letE` binders preserved by
`MVarId.revert` and ζ-reduces any `let` binder whose original fvar is in `skipSet`. -/
private partial def withLetForallBoundedTelescope {α : Type} (e : Expr)
    (reverted : Array FVarId) (skipSet : FVarIdSet)
    (k : Std.HashMap FVarId Expr → Array Expr → Expr → MetaM α)
    (idx : Nat := 0) (origToNew : Std.HashMap FVarId Expr := {})
    (acc : Array Expr := #[]) : MetaM α := do
  if idx >= reverted.size then
    return ← k origToNew acc e
  let origFv := reverted[idx]!
  match ← instantiateMVars e with
  | .mdata _ b =>
    withLetForallBoundedTelescope b reverted skipSet k idx origToNew acc
  | .forallE name dom body bi =>
    withLocalDecl name bi dom fun x =>
      withLetForallBoundedTelescope (body.instantiate1 x) reverted skipSet k
        (idx + 1) (origToNew.insert origFv x) (acc.push x)
  | .letE name ty val body nondep =>
    if skipSet.contains origFv then
      withLetForallBoundedTelescope (body.instantiate1 val) reverted skipSet k
        (idx + 1) origToNew acc
    else
      withLetDecl name ty val (nondep := nondep) fun x =>
        withLetForallBoundedTelescope (body.instantiate1 x) reverted skipSet k
          (idx + 1) (origToNew.insert origFv x) (acc.push x)
  | e =>
    throwError "mutual_induction: expected {reverted.size - idx} more binder(s) \
      after revert, got{indentExpr e}"

/-- Close `body` over `vars`, emitting `Expr.letE` for `let`-bound fvars and `Expr.forallE` for
regular fvars (never dropping or generalizing `let` binders). -/
private def mkForallOrLetFVars (vars : Array Expr) (body : Expr) : MetaM Expr := do
  let mut acc := body
  for i in [:vars.size] do
    let x := vars[vars.size - 1 - i]!
    let decl ← x.fvarId!.getDecl
    let abs := acc.abstract #[x]
    match decl with
    | .ldecl (nondep := nd) .. =>
      acc := .letE decl.userName decl.type decl.value abs nd
    | .cdecl .. =>
      acc := .forallE decl.userName decl.type abs decl.binderInfo
  return acc

/-- Close `body` over `vars`, emitting `Expr.letE` for `let`-bound fvars and `Expr.lam` for
regular fvars (never dropping or generalizing `let` binders). -/
private def mkLambdaOrLetFVars (vars : Array Expr) (body : Expr) : MetaM Expr := do
  let mut acc := body
  for i in [:vars.size] do
    let x := vars[vars.size - 1 - i]!
    let decl ← x.fvarId!.getDecl
    let abs := acc.abstract #[x]
    match decl with
    | .ldecl (nondep := nd) .. =>
      acc := .letE decl.userName decl.type decl.value abs nd
    | .cdecl .. =>
      acc := .lam decl.userName decl.type abs decl.binderInfo
  return acc

/-- Result of preparing one goal for mutual induction. -/
private structure PreparedGoal where
  indName : Name
  gMotive : MVarId
  motive : Expr
  eqsAdded : Bool
  params : Array Expr
  paramDeps : FVarIdSet
  introducedFVars : Array FVarId

/-- Prepare a single goal for mutual induction: locate its premise, abstract any non-variable or
duplicate indices, revert requested `generalizing` variables and any extra leading binders
introduced by `findPremise`, and construct the motive and bridge goal whose binder order strictly
matches the recursor motive. -/
private def prepareGoal (anchorName : Name) (iA : InductiveVal) (g : MVarId)
    (genIds : Array Ident) : TacticM PreparedGoal := do
  let (nm, hId, g, introducedFVars) ← findPremise anchorName iA.all g
  if (← g.withContext do return (← hId.getDecl).isLet) then
    let hName ← g.withContext hId.getUserName
    throwError "mutual_induction: cannot induct on let-bound hypothesis '{hName}'"
  let .inductInfo indVal ← getConstInfo nm
    | throwError "mutual_induction: '{nm}' is not an inductive type"
  let (g, idxFVars, hId, eqsAdded) ← abstractNonVarIndices g hId indVal.numParams
  let (toRevert, params, paramDeps, fwdLetSet) ← g.withContext do
    let rawHTp ← instantiateMVars (← hId.getType)
    let hTp ← whnfR rawHTp
    let args := hTp.getAppArgs
    if args.size < indVal.numParams then
      throwError "mutual_induction: premise type has fewer arguments than parameters:\
        {indentExpr hTp}"
    let params := args[:indVal.numParams].toArray
    let paramDeps ← collectParamDeps params
    let idxTypes ← idxFVars.mapM fun fv => do instantiateMVars (← fv.getType)
    let idxAndPremDeps ← collectParamDeps (idxTypes ++ #[rawHTp, hTp])
    let idxSet : FVarIdSet := idxFVars.foldl (·.insert ·) {}
    let lctx ← getLCtx
    let mut out : Array FVarId := #[]
    for id in genIds do
      let mut found? : Option LocalDecl := none
      for decl in lctx do
        if decl.isImplementationDetail then continue
        if decl.userName == id.getId then
          found? := some decl
      let some decl := found?
        | throwErrorAt id "mutual_induction: unknown local hypothesis '{id}'"
      let fv := decl.fvarId
      if paramDeps.contains fv then
        throwErrorAt id "mutual_induction: cannot generalize parameter '{id}'"
      if fv == hId then
        throwErrorAt id "mutual_induction: cannot generalize major premise '{id}'"
      if !idxSet.contains fv && idxAndPremDeps.contains fv then
        throwErrorAt id "mutual_induction: cannot generalize dependency of index/premise '{id}'"
      if !idxSet.contains fv && !out.contains fv then
        out := out.push fv
    -- Automatically revert extra binders introduced by `findPremise` (non-parameter, non-index,
    -- non-index/premise dependency) so motives never contain out-of-scope free variables.
    for fv in introducedFVars do
      if !lctx.contains fv then continue
      if paramDeps.contains fv then continue
      if fv == hId then continue
      if idxAndPremDeps.contains fv then continue
      if !idxSet.contains fv && !out.contains fv then
        out := out.push fv
    -- Collect any `let`-bound declarations outside `toRevert` that forward-depend on `toRevert`
    -- (transitively), so they can be reverted together and ζ-reduced without breaking order.
    let toRevertSet : FVarIdSet := (idxFVars ++ #[hId] ++ out).foldl (·.insert ·) {}
    let mut fwdLets : Array FVarId := #[]
    let mut fwdLetSet : FVarIdSet := {}
    for decl in lctx do
      if decl.isImplementationDetail || toRevertSet.contains decl.fvarId then continue
      let typeDeps := (Lean.collectFVars {} decl.type).fvarSet
      let valDeps := match decl.value? with
        | some v => (Lean.collectFVars {} v).fvarSet
        | none => {}
      let hasDep := typeDeps.any (fun d => toRevertSet.contains d || fwdLetSet.contains d) ||
        valDeps.any (fun d => toRevertSet.contains d || fwdLetSet.contains d)
      if hasDep && decl.isLet then
        fwdLets := fwdLets.push decl.fvarId
        fwdLetSet := fwdLetSet.insert decl.fvarId
    let allRevertSet : FVarIdSet := fwdLetSet.foldl (init := toRevertSet) (·.insert ·)
    let toRevertOrdered : Array FVarId :=
      if fwdLets.isEmpty then
        idxFVars ++ #[hId] ++ out
      else
        lctx.foldl (init := #[]) fun acc decl =>
          if allRevertSet.contains decl.fvarId then acc.push decl.fvarId else acc
    return (toRevertOrdered, params, paramDeps, fwdLetSet)
  let (reverted, gRev) ← try
    g.revert toRevert (preserveOrder := true)
  catch e =>
    let blocking? ← g.withContext do
      let lctx ← getLCtx
      let toRevertSet : FVarIdSet := toRevert.foldl (·.insert ·) {}
      for decl in lctx do
        if decl.isImplementationDetail || toRevertSet.contains decl.fvarId then continue
        let typeDeps := (Lean.collectFVars {} decl.type).fvarSet
        let valDeps := match decl.value? with
          | some v => (Lean.collectFVars {} v).fvarSet
          | none => {}
        if typeDeps.any toRevertSet.contains || valDeps.any toRevertSet.contains then
          return some decl.userName
      return none
    if let some bName := blocking? then
      throwError "mutual_induction: cannot revert indices/premise because local declaration \
        '{bName}' depends on them"
    else
      throw e
  let (gMotive, motive) ← gRev.withContext do
    -- Construct `desiredType`, `motive`, and the abstracted `bridge` inside the reverted
    -- telescope, then allocate `gMotive` in `gRev`'s clean local context so reverted fvars never
    -- leak into minor-premise goals.
    let (desiredType, motive, bridgeBody) ←
      withLetForallBoundedTelescope (← gRev.getType) reverted fwdLetSet
        fun origToNew xs body => do
          let idxVars ← idxFVars.mapM fun fv => do
            let some e := origToNew[fv]?
              | throwError "mutual_induction: missing reverted index variable"
            if (← e.fvarId!.getDecl).isLet then
              throwError "mutual_induction: index variable became let-bound after revert"
            return e
          let some hVar := origToNew[hId]?
            | throwError "mutual_induction: missing reverted major premise"
          if (← hVar.fvarId!.getDecl).isLet then
            throwError "mutual_induction: major premise became let-bound after revert"
          let mut keySet : FVarIdSet := {}
          for v in idxVars do
            keySet := keySet.insert v.fvarId!
          keySet := keySet.insert hVar.fvarId!
          let bodyExtras := xs.filter fun x => !keySet.contains x.fvarId!
          let nonLetExtras ← bodyExtras.filterM fun x => do
            return !(← x.fvarId!.getDecl).isLet
          let motiveBody ← mkForallOrLetFVars bodyExtras body
          let motive ← mkLambdaOrLetFVars (idxVars ++ #[hVar]) motiveBody
          let desiredType ← mkForallOrLetFVars (idxVars ++ #[hVar]) motiveBody
          let bridgeBody ← withLocalDeclD `_motiveMVar desiredType fun mVar => do
            let br ← mkLambdaOrLetFVars xs (mkAppN mVar (idxVars ++ #[hVar] ++ nonLetExtras))
            return br.abstract #[mVar]
          return (desiredType, motive, bridgeBody)
    let gMotive ← mkFreshExprSyntheticOpaqueMVar desiredType (← gRev.getTag)
    gRev.assign (bridgeBody.instantiate1 gMotive)
    return (gMotive.mvarId!, motive)
  return { indName := nm, gMotive, motive, eqsAdded, params, paramDeps, introducedFVars }

/-- Close a minor goal whose reduced conclusion is `True` or `PUnit.{u}`. -/
private def tryCloseTrivial (g : MVarId) : MetaM Bool := do
  let saved ← saveState
  try
    let closed ← g.withContext do
      let tp ← instantiateMVars (← g.getType)
      forallTelescopeReducing tp fun xs body => do
        let body ← whnfR body
        if body.isConstOf ``True then
          g.assign (← mkLambdaFVars xs (mkConst ``True.intro))
          return true
        else if let .const ``PUnit lvls := body then
          g.assign (← mkLambdaFVars xs (mkConst ``PUnit.unit lvls))
          return true
        else
          return false
    if closed then return true
    restoreState saved
    return false
  catch _ =>
    restoreState saved
    return false

/-- Close a minor goal if it has an equality hypothesis between two distinct constructors. -/
private def tryCloseContradictoryEq (g : MVarId) : MetaM Bool := do
  let saved ← saveState
  try
    let (fvars, g') ← g.intros
    let closed ← g'.withContext do
      for fv in fvars do
        if ← g'.isAssigned then return true
        let iterSaved ← saveState
        try
          let ty ← whnfR (← instantiateMVars (← fv.getType))
          let_expr Eq _ lhs rhs := ty | continue
          let lhs ← whnfR lhs
          let rhs ← whnfR rhs
          let some c1 ← isConstructorApp? lhs | continue
          let some c2 ← isConstructorApp? rhs | continue
          if c1.name != c2.name then
            match ← Lean.Meta.injection g' fv with
            | .solved => return true
            | .subgoal .. =>
              restoreState iterSaved
              continue
        catch _ =>
          restoreState iterSaved
          continue
      return false
    if closed then return true
    restoreState saved
    return false
  catch _ =>
    restoreState saved
    return false

/-- Recursively ζ-delta reduce any `let`-bound free variable occurring in `e` not in `keep`. -/
private partial def zetaDeltaNotIn (keep : FVarIdSet) (e : Expr) : MetaM Expr := do
  let lctx ← getLCtx
  let e ← instantiateMVars e
  let mut toExpand : Array FVarId := #[]
  for fv in (Lean.collectFVars {} e).fvarSet do
    if keep.contains fv then continue
    if let some decl := lctx.find? fv then
      if decl.isLet then
        toExpand := toExpand.push fv
  if toExpand.isEmpty then
    return e
  let e' ← Lean.Meta.zetaDeltaFVars e toExpand
  if e' == e then
    return e
  zetaDeltaNotIn keep e'

/-- Unify prepared motives with `family`, fill omitted motives with `True`/`PUnit`, apply the
recursors, and filter out trivial or contradictory minor-premise goals. -/
private def finishMutualInduction (family : MutualFamily) (prepared : List PreparedGoal)
    (commonFVars? : Option FVarIdSet := none) :
    MetaM (List MVarId) := do
  let outerLCtx ← getLCtx
  let sharedFVars : FVarIdSet :=
    commonFVars?.getD (outerLCtx.foldl (init := {}) fun acc decl => acc.insert decl.fvarId)
  let mut typeToGoal : Std.HashMap Name MVarId := {}
  let mut anyEqsAdded := false
  for p in prepared do
    if p.eqsAdded then anyEqsAdded := true
    let nm := p.indName
    let gMotive := p.gMotive
    let some m := family.typeToMotive[nm]?
      | throwError "mutual_induction: goal matches no recursor motive for '{nm}'{indentD gMotive}"
    let motive ← gMotive.withContext do
      let m0 ← instantiateMVars p.motive
      let allShared := (Lean.collectFVars {} m0).fvarSet.all sharedFVars.contains
      if allShared then
        return m0
      let m1 ← zetaDeltaNotIn sharedFVars m0
      for fv in (Lean.collectFVars {} m1).fvarSet do
        if !sharedFVars.contains fv then
          let fvName ← fv.getUserName
          throwError "mutual_induction: motive for '{nm}' references local variable '{fvName}' \
            not in scope in all goals"
      return m1
    let mTp ← instantiateMVars (← m.getType)
    let mTpOk ← gMotive.withContext do
      let lctx ← getLCtx
      return (Lean.collectFVars {} mTp).fvarSet.all lctx.contains
    unless mTpOk do
      throwError "mutual_induction: recursor motive type for '{nm}' references a free variable \
        not in scope in this goal"
    let motiveTp ← gMotive.withContext (inferType motive)
    unless ← gMotive.withContext (isDefEq mTp motiveTp) do
      throwError "mutual_induction: motive type for '{nm}'{indentExpr motiveTp}\n\
        does not match recursor motive type{indentExpr mTp}"
    if let some gPrev := typeToGoal[nm]? then
      throwError "mutual_induction: multiple goals eliminate '{nm}':{indentD gMotive}\n\
        and{indentD gPrev}"
    unless ← gMotive.withContext (isDefEq (Expr.mvar m) motive) do
      throwError "mutual_induction: failed to unify motive for '{nm}'"
    typeToGoal := typeToGoal.insert nm gMotive
  -- Set omitted motives to `fun .. => True` (for `Prop`) or `fun .. => PUnit.{u}` (for `Sort u`).
  for nm in family.indVal.all do
    if !typeToGoal.contains nm then
      let m := family.typeToMotive[nm]!
      let mTp ← m.getType
      let defaultMotive ← forallTelescopeReducing mTp fun xs body => do
        let body ← whnfR body
        let trivial ← match body with
          | .sort .zero => pure (mkConst ``True)
          | .sort u => pure (mkConst ``PUnit [u])
          | _ =>
            throwError "mutual_induction: expected a sort for motive '{nm}', got{indentExpr body}"
        mkLambdaFVars xs trivial
      unless ← isDefEq (Expr.mvar m) defaultMotive do
        throwError "mutual_induction: failed to assign default motive for '{nm}'"
  -- Create minor-premise goals preserving exact recursor tags (required by `grind_cases`).
  let (indGoals, _, _) ← forallMetaBoundedTelescope family.minorsType family.recInfo.numMinors
  for nm in family.indVal.all do
    let some g := typeToGoal[nm]? | continue
    let .recInfo iRec ← getConstInfo (mkRecName nm)
      | throwError "mutual_induction: missing recursor for '{nm}'"
    if iRec.levelParams.length != family.levels.size then
      throwError "mutual_induction: recursor level count mismatch for '{nm}'"
    if iRec.numParams != family.paramMVars.size then
      throwError "mutual_induction: recursor parameter count mismatch for '{nm}'"
    if iRec.numMotives != family.motiveMVars.size then
      throwError "mutual_induction: recursor motive count mismatch for '{nm}'"
    if iRec.numMinors != indGoals.size then
      throwError "mutual_induction: recursor minor count mismatch for '{nm}'"
    let recConst := mkConst iRec.name family.levels.toList
    let pf := mkAppN recConst (family.paramMVars ++ family.motiveMVars ++ indGoals)
    g.assign pf
  -- Filter out trivial (`True` / `PUnit`) goals and impossible constructor-equation goals.
  let mut remaining : List MVarId := []
  for gExpr in indGoals do
    let mg := gExpr.mvarId!
    if ← mg.isAssigned then continue
    if ← tryCloseTrivial mg then continue
    if anyEqsAdded then
      if ← tryCloseContradictoryEq mg then continue
    remaining := remaining ++ [mg]
  return remaining

/-- Core mutual induction engine operating on an explicit list of target goals. Returns the
remaining open minor-premise goals. -/
private def runMutualInduction (A : Ident) (goals : List MVarId) (genIds : Array Ident) :
    TacticM (List MVarId) := do
  if goals.isEmpty then
    throwError "mutual_induction: no goals to solve"
  let (nmA, iA) ← lookupMutualInductive A
  match goals with
  | [g] =>
    -- Single-goal mode: prepare first so any parameters introduced by `findPremise` are already
    -- in `gMotive`'s local context when `initMutualFamily` creates recursor metavariables.
    let p ← prepareGoal nmA iA g genIds
    p.gMotive.withContext do
      let family ← initMutualFamily nmA iA
      finishMutualInduction family [p]
  | _ =>
    let prepared ← goals.mapM fun g => prepareGoal nmA iA g genIds
    let lctxs ← prepared.mapM fun p => p.gMotive.withContext getLCtx
    let commonFVars : FVarIdSet :=
      match lctxs with
      | [] => {}
      | first :: rest =>
        first.foldl (init := {}) fun acc decl =>
          if rest.all (·.contains decl.fvarId) then acc.insert decl.fvarId else acc
    let commonLCtx : LocalContext :=
      match lctxs with
      | [] => .empty
      | first :: _ =>
        first.foldl (init := first) fun acc decl =>
          if commonFVars.contains decl.fvarId then acc else acc.erase decl.fvarId
    let commonInsts : LocalInstances ←
      match prepared with
      | [] => pure #[]
      | first :: _ =>
        first.gMotive.withContext do
          return (← getLocalInstances).filter fun inst =>
            inst.fvar.isFVar && commonFVars.contains inst.fvar.fvarId!
    let normParamsList ← prepared.mapM fun p => p.gMotive.withContext do
      let nps ← p.params.mapM fun e => zetaDeltaNotIn commonFVars e
      for np in nps do
        for fv in (Lean.collectFVars {} np).fvarSet do
          if !commonFVars.contains fv then
            let fvName ← fv.getUserName
            throwError "mutual_induction: parameter '{fvName}' is not in scope in all goals; \
              introduce shared parameters before applying mutual_induction to multiple goals"
      return nps
    withLCtx commonLCtx commonInsts do
      let family ← initMutualFamily nmA iA
      for (p, normParams) in prepared.zip normParamsList do
        for j in [:family.paramMVars.size] do
          unless j < normParams.size do continue
          let ok ← p.gMotive.withContext (isDefEq family.paramMVars[j]! normParams[j]!)
          unless ok do
            let p1 ← instantiateMVars family.paramMVars[j]!
            let p2 ← instantiateMVars normParams[j]!
            throwError "mutual_induction: parameter mismatch across goals for '{p.indName}':\
              {indentExpr p1}\nand{indentExpr p2}"
      finishMutualInduction family prepared (some commonFVars)

/-- Elaborate `mutual_induction A [generalizing ...]` on the main goal (splitting top-level `∧`). -/
def elabMutualInduction (A : Ident) (genIds : Array Ident := #[]) : TacticM Unit :=
  withMainContext do
    let g ← getMainGoal
    let goals ← splitConjunctions g (← g.getType)
    let remaining ← runMutualInduction A goals genIds
    replaceMainGoal remaining

/-- Elaborate `mutual_induction A * [generalizing ...]` across all currently open goals. -/
def elabMutualInductionAll (A : Ident) (genIds : Array Ident := #[]) : TacticM Unit :=
  withMainContext do
    let goals ← getGoals
    let remaining ← runMutualInduction A goals genIds
    setGoals remaining

/-- `mutual_induction Foo [generalizing x y ...]` eliminates the mutual inductive family that
`Foo` is part of on the main goal (splitting top-level conjunctions `∧`). -/
scoped syntax (name := mutualInductionTac)
  "mutual_induction " ident (" generalizing" (ppSpace colGt ident)+)? : tactic

/-- `mutual_induction Foo * [generalizing x y ...]` eliminates the mutual inductive family that
`Foo` is part of across all currently open goals (one goal per motive, without needing `∧`). -/
scoped syntax (name := mutualInductionAllTac)
  "mutual_induction " ident " *" (" generalizing" (ppSpace colGt ident)+)? : tactic

elab_rules : tactic
  | `(tactic| mutual_induction $A:ident) =>
    elabMutualInduction A
  | `(tactic| mutual_induction $A:ident generalizing $ids:ident*) =>
    elabMutualInduction A ids
  | `(tactic| mutual_induction $A:ident *) =>
    elabMutualInductionAll A
  | `(tactic| mutual_induction $A:ident * generalizing $ids:ident*) =>
    elabMutualInductionAll A ids

/-! ## Multi-theorem mutual induction command -/

/-- Declare multiple theorems simultaneously proved by a single `mutual_induction` call.

Each theorem is projected from a single conjunction theorem (private unless `as <name>` is
supplied), preserving all exact theorem names, signatures, universe parameters, and docstrings.

Constraints: theorems must be `Prop`-valued (combined with `∧`), `generalizing` is not supported
here yet, and any section variable used by one theorem is shared across the projected theorems. -/
scoped syntax (name := mutualTheoremsCmd)
  "mutual_theorems " ident (" as " ident)?
  (ppLine (docComment)? "theorem " declId declSig)+
  ppLine "by " tacticSeq : command

/-- Turn a `declSig` into a `term` representing its `∀`-closed type. -/
private def declSigToForallTerm (sig : TSyntax ``Parser.Command.declSig) :
    CommandElabM (TSyntax `term) := do
  let `(Parser.Command.declSig| $binders* : $ty) := sig
    | throwErrorAt sig "mutual_theorems: invalid theorem signature"
  if binders.isEmpty then
    return ty
  else
    let bs : Array (TSyntax ``Parser.Term.bracketedBinder) ← binders.mapM fun b =>
      pure ⟨b.raw⟩
    `(∀ $bs*, $ty)

/-- Extract explicit universe level parameter identifiers from a `declId`. -/
private def getDeclIdUnivParams (declId : TSyntax ``Parser.Command.declId) :
    CommandElabM (Array Ident) := do
  let `(Parser.Command.declId| $_:ident $[.{$us,*}]?) := declId
    | throwErrorAt declId "mutual_theorems: invalid theorem identifier"
  match us with
  | some arr => return arr.getElems
  | none => return #[]

/-- Build a `declId` for `auxName` carrying explicit universe parameters `univParams`. -/
private def mkAuxDeclId (auxName : Ident) (univParams : Array Ident) :
    CommandElabM (TSyntax ``Parser.Command.declId) := do
  if univParams.isEmpty then
    `(Parser.Command.declId| $auxName:ident)
  else
    `(Parser.Command.declId| $auxName:ident.{$univParams,*})

/-- Inspect a conjunction theorem's type to extract leading section-variable binders introduced
before the top-level `And`. -/
private partial def getConjSectionBinders (e : Expr) (acc : Array (Name × BinderInfo) := #[]) :
    Array (Name × BinderInfo) :=
  if e.isAppOfArity ``And 2 then
    acc
  else
    match e with
    | .forallE name _ body bi => getConjSectionBinders body (acc.push (name, bi))
    | _ => acc

/-- Count leading syntactic `.forallE` binders in `e`. -/
private partial def countLeadingForalls (e : Expr) (acc : Nat := 0) : Nat :=
  match e with
  | .forallE _ _ body _ => countLeadingForalls body (acc + 1)
  | _ => acc

/-- Take the first `count` leading syntactic `.forallE` binders from `e`. -/
private partial def takeLeadingForalls (e : Expr) (count : Nat)
    (acc : Array (Name × BinderInfo) := #[]) : Array (Name × BinderInfo) :=
  if count == 0 then
    acc
  else
    match e with
    | .forallE name _ body bi => takeLeadingForalls body (count - 1) (acc.push (name, bi))
    | _ => acc

/-- Bind pre-solved auto-bound local declarations in dependency order, substituting earlier
re-bound free variables into later declaration types. -/
private def withPreboundFVars {α : Type} (decls : List (FVarId × Name × BinderInfo × Expr))
    (oldFVars newFVars : Array Expr) (k : TermElabM α) : TermElabM α := do
  match decls with
  | [] => k
  | (oldFid, userName, bi, ty) :: rest =>
    let savedInsts ← getLocalInstances
    let ty' := ty.replaceFVars oldFVars newFVars
    withLocalDecl userName bi ty' fun newFVar => do
      withLCtx (← getLCtx) savedInsts <|
        withPreboundFVars rest (oldFVars.push (mkFVar oldFid)) (newFVars.push newFVar) k

/-- Topologically sort `needed` auto-bound declarations so dependencies precede dependents. -/
private partial def topoSortAutoDecls
    (declMap : Std.HashMap FVarId (Name × BinderInfo × Expr))
    (needed : Array FVarId) : Array (FVarId × Name × BinderInfo × Expr) := Id.run do
  let mut visited : Std.HashSet FVarId := {}
  let mut out : Array (FVarId × Name × BinderInfo × Expr) := #[]
  let rec visit (fid : FVarId) (vis : Std.HashSet FVarId)
      (acc : Array (FVarId × Name × BinderInfo × Expr)) :
      Std.HashSet FVarId × Array (FVarId × Name × BinderInfo × Expr) :=
    if vis.contains fid then
      (vis, acc)
    else
      match declMap.get? fid with
      | none => (vis, acc)
      | some (nm, bi, ty) =>
        let vis := vis.insert fid
        let deps := (Lean.collectFVars {} ty).fvarIds
        let (vis, acc) := deps.foldl (init := (vis, acc)) fun (v, a) dep =>
          if declMap.contains dep then visit dep v a else (v, a)
        (vis, acc.push (fid, nm, bi, ty))
  for fid in needed do
    let (v, a) := visit fid visited out
    visited := v
    out := a
  return out

/-- Extend `baseLvls` with any names in `explicitUnivs` not already present. -/
private def extendLevelNames (baseLvls : List Name) (explicitUnivs : Array Ident) : List Name :=
  explicitUnivs.foldl (init := baseLvls) fun lvls u =>
    let nm := u.getId
    if lvls.contains nm then lvls else nm :: lvls

/-- Elaborate each theorem's type syntax in an isolated snapshot of the pre-`aux` environment to
recover Lean's exact user-declared and auto-bound universe parameter names (in reverse declaration
order), along with its leading `∀` count. Matches `Lean.Elab.Command.runTermElabM` and
`Lean.Elab.MutualDef.elabHeaders` without leaking messages, `InfoTree` nodes, traces, or env
updates. When `tys.size >= 2`, first elaborates `conjTy` to resolve the types of shared auto-bound
term variables (e.g. scrutinees of `match x` or bases of dot notation `x.succ`) and pre-binds all
resolved auto-bound variables (plus their transitive auto-bound dependencies) in
topological order so that even terms elaborated and discarded by custom elaborators see their
resolved types. -/
private def elabAllTheoremHeaders (preAuxEnv : Environment) (conjTy : TSyntax `term)
    (tys : Array (TSyntax `term)) (idUnivs : Array (Array Ident))
    (allUnivParams : Array Ident) : CommandElabM (Array (List Name × Nat)) := do
  let savedState ← get
  try
    modify fun s => { s with env := preAuxEnv }
    runTermElabM fun _ => do
      let baseLvls ← Term.getLevelNames
      let baseLCtx ← getLCtx
      let baseInsts ← getLocalInstances
      let elabOne (ty : TSyntax `term) (explicitUnivs : Array Ident) :
          TermElabM (List Name × Nat) := do
        let elabLvls := extendLevelNames baseLvls explicitUnivs
        Term.withLevelNames elabLvls <| Term.withAutoBoundImplicit do
          let e ← Term.elabType ty
          Term.synthesizeSyntheticMVarsNoPostponing
          let e ← instantiateMVars e
          let lvls ← Term.getLevelNames
          return (lvls, countLeadingForalls e)
      if tys.size < 2 then
        let res ← elabOne tys[0]! idUnivs[0]!
        return #[res]
      let conjLvls := extendLevelNames baseLvls allUnivParams
      Term.withLevelNames conjLvls <| Term.withAutoBoundImplicit do
        let _ ← Term.elabType conjTy
        Term.synthesizeSyntheticMVarsNoPostponing
        let rawAutos := (← readThe Term.Context).autoBoundImplicitContext
          |>.map (·.boundVariables.toArray) |>.getD #[]
        let mut declMap : Std.HashMap FVarId (Name × BinderInfo × Expr) := {}
        let mut termAutos : Array FVarId := #[]
        for a in rawAutos do
          if let .fvar fid := a then
            let decl ← fid.getDecl
            let ty ← instantiateMVars (← inferType a)
            declMap := declMap.insert fid (decl.userName, decl.binderInfo, ty)
            if !ty.isMVar then
              termAutos := termAutos.push fid
        let prebound := topoSortAutoDecls declMap termAutos
        let savedAfterConj ← saveState
        let mut results : Array (List Name × Nat) := Array.mkEmpty tys.size
        for i in [:tys.size] do
          let res ←
            try
              withLCtx baseLCtx baseInsts <|
                withPreboundFVars prebound.toList #[] #[] <|
                  elabOne tys[i]! idUnivs[i]!
            finally
              savedAfterConj.restore (restoreInfo := true)
          results := results.push res
        return results
  finally
    set savedState

/-- Emit a projected theorem via `addDecl`, preserving exact `BinderInfo`, docstrings,
declaration ranges, `_root_.` resolution, and exact per-theorem universe parameter order matching
`Lean.Elab.sortDeclLevelParams` (`[scopeLevels.reverse, secVarLvls, explicitUnivs, autoBound]`
from `userLvlsRev`, followed by any remaining `levelMVarToParam` parameters or levels only resolved
inside the shared `aux` elaboration in `auxInfo.levelParams` order — creation order for
`header.type` holes and `Name.lt` order for section-variable holes, matching Lean 4.34.1
`MutualDef.levelMVarToParamHeaders`; `secVarLvls` includes all in-scope section variables' universe
levels, and unused explicit universe parameters are rejected for single public-`aux` theorems via
`aux` and retained on individual members when `n >= 2` provided the parameter is used elsewhere in
`aux` (otherwise rejected via `aux`)). -/
private def addProjectedTheorem (id : TSyntax ``Parser.Command.declId)
    (doc? : Option (TSyntax ``Parser.Command.docComment))
    (auxConstName : Name) (auxInfo : ConstantInfo)
    (explicitUnivs : Array Ident) (userLvlsRev : List Name)
    (secCount idx n : Nat) : CommandElabM Unit := do
  let `(Parser.Command.declId| $shortId:ident $[.{$_us,*}]?) := id
    | throwErrorAt id "mutual_theorems: invalid theorem identifier"
  let (fullName, _) ← liftCoreM <| Elab.mkDeclName (← getCurrNamespace) {} shortId.getId
  let explicitSet : Std.HashSet Name :=
    explicitUnivs.foldl (init := {}) fun s u => s.insert u.getId
  let (thmType, thmValue, thmLvlNames) ← liftTermElabM do
    let initLvls : List Level := auxInfo.levelParams.map mkLevelParam
    let auxConstRaw := mkConst auxConstName initLvls
    let (rawType, rawValue) ←
      forallBoundedTelescope auxInfo.type (some secCount) fun secVars conjBody => do
        let mut curTy := conjBody
        let mut curPf := mkAppN auxConstRaw secVars
        if n > 1 then
          for _ in [:idx] do
            let_expr And _ Q := ← whnfR curTy
              | throwError "mutual_theorems: expected conjunction in auxiliary theorem type"
            curTy := Q
            curPf ← mkAppM ``And.right #[curPf]
          if idx + 1 < n then
            let_expr And P _ := ← whnfR curTy
              | throwError "mutual_theorems: expected conjunction in auxiliary theorem type"
            curTy := P
            curPf ← mkAppM ``And.left #[curPf]
        let finalType ← mkForallFVars secVars curTy
        let finalValue ← mkLambdaFVars secVars curPf
        return (finalType, finalValue)
    let usedParams := (Lean.collectLevelParams {} rawType).params
    let usedLvls : Std.HashSet Name := usedParams.foldl (init := {}) (·.insert ·)
    let lvlExprs : List Level := auxInfo.levelParams.map fun u =>
      if usedLvls.contains u || explicitSet.contains u then
        mkLevelParam u
      else
        Level.zero
    let baseLvlNames : List Name :=
      userLvlsRev.foldl (init := []) fun acc u =>
        if (usedLvls.contains u || explicitSet.contains u) && !acc.contains u then
          u :: acc
        else
          acc
    let remaining := auxInfo.levelParams.filter fun u =>
      usedLvls.contains u && !baseLvlNames.contains u
    let thmLvlNames := baseLvlNames ++ remaining
    let finalType := rawType.instantiateLevelParams auxInfo.levelParams lvlExprs
    let finalValue := rawValue.instantiateLevelParams auxInfo.levelParams lvlExprs
    return (finalType, finalValue, thmLvlNames)
  liftCoreM do
    addDecl <| .thmDecl {
      name := fullName
      levelParams := thmLvlNames
      type := thmType
      value := thmValue
    }
    addDeclarationRangesFromSyntax fullName id shortId
    if let some doc := doc? then
      addDocStringCore fullName (← getDocStringText doc)

/-- Count error-severity messages in `log`. -/
private def countErrorMessages (log : MessageLog) : Nat :=
  let count (arr : PersistentArray Message) :=
    arr.foldl (init := 0) fun acc m => if m.severity == .error then acc + 1 else acc
  count log.reported + count log.unreported

elab_rules : command
  | `(command|
      mutual_theorems $A:ident $[as $auxOpt:ident]?
        $[ $[$doc?s:docComment]? theorem $ids:declId $sigs:declSig ]*
      by $tac:tacticSeq) => do
    let n := ids.size
    if n == 0 then
      throwError "mutual_theorems: expected at least one theorem declaration"
    let tys ← sigs.mapM declSigToForallTerm
    let mut conjTy := tys.back!
    for i in [:tys.size - 1] do
      let idx := tys.size - 2 - i
      conjTy ← `($(tys[idx]!) ∧ $conjTy)
    let idUnivs ← ids.mapM getDeclIdUnivParams
    let scopeLevels := (← getScope).levelNames
    let mut univParams : Array Ident := #[]
    let mut seenUnivs : Std.HashSet Name := {}
    for us in idUnivs do
      let mut localSeen : Std.HashSet Name := {}
      for u in us do
        let nm := u.getId
        if localSeen.contains nm || scopeLevels.contains nm then
          throwErrorAt u "a universe level named '{nm}' has already been declared"
        localSeen := localSeen.insert nm
        if !seenUnivs.contains nm then
          seenUnivs := seenUnivs.insert nm
          univParams := univParams.push u
    let isPublicAux := auxOpt.isSome
    let auxName ← match auxOpt with
      | some id => pure id
      | none =>
        let nm ← liftCoreM <| mkFreshUserName `mutual_theorems_aux
        pure (mkIdent nm)
    let auxDeclId ← mkAuxDeclId auxName univParams
    let mutLead ← `(tactic| mutual_induction $A)
    let combined : TSyntax ``Parser.Tactic.tacticSeq ← match tac.raw with
      | .node _ ``Parser.Tactic.tacticSeq
          #[.node info ``Parser.Tactic.tacticSeq1Indented #[arr]] =>
        let newElems := #[mutLead.raw, mkAtom ";"] ++ arr.getArgs
        pure ⟨.node .none ``Parser.Tactic.tacticSeq #[
          .node info ``Parser.Tactic.tacticSeq1Indented #[.node .none nullKind newElems]
        ]⟩
      | .node _ ``Parser.Tactic.tacticSeq
          #[.node info ``Parser.Tactic.tacticSeqBracketed #[lb, arr, rb]] =>
        let newElems := #[mutLead.raw, mkAtom ";"] ++ arr.getArgs
        pure ⟨.node .none ``Parser.Tactic.tacticSeq #[
          .node info ``Parser.Tactic.tacticSeqBracketed #[lb, .node .none nullKind newElems, rb]
        ]⟩
      | _ =>
        throwErrorAt tac "mutual_theorems: unsupported tactic sequence syntax"
    if n == 1 && !isPublicAux then
      let doc? := doc?s[0]!
      let id := ids[0]!
      let forallTy := tys[0]!
      let cmd ← match doc? with
        | some doc => `(command| $doc:docComment theorem $id:declId : $forallTy := by $combined)
        | none => `(command| theorem $id:declId : $forallTy := by $combined)
      elabCommand cmd
      return
    let preAuxEnv := (← get).env
    let savedAuxErrorCount := countErrorMessages (← get).messages
    withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) do
      if isPublicAux then
        let cmd ← `(command|
          theorem $auxDeclId:declId : $conjTy := by $combined:tacticSeq)
        elabCommand cmd
      else
        let cmd ← `(command|
          private theorem $auxDeclId:declId : $conjTy := by $combined:tacticSeq)
        elabCommand cmd
    if countErrorMessages (← get).messages > savedAuxErrorCount then
      modify fun s => { s with env := preAuxEnv }
      return
    try
      let auxConstName ← liftCoreM <| realizeGlobalConstNoOverload auxName
      let auxInfo ← liftCoreM <| getConstInfo auxConstName
      let headers ← elabAllTheoremHeaders preAuxEnv conjTy tys idUnivs univParams
      let (userLvlsRevs, secBinders) :=
        if n >= 2 then
          (headers.map (·.1), getConjSectionBinders auxInfo.type)
        else
          let (rev, bodyForalls) := headers[0]!
          let totalForalls := countLeadingForalls auxInfo.type
          let secCount := totalForalls - bodyForalls
          (#[rev], takeLeadingForalls auxInfo.type secCount)
      for i in [:n] do
        addProjectedTheorem ids[i]! doc?s[i]! auxConstName auxInfo
          idUnivs[i]! userLvlsRevs[i]! secBinders.size i n
      if countErrorMessages (← get).messages > savedAuxErrorCount then
        modify fun s => { s with env := preAuxEnv }
    catch e =>
      modify fun s => { s with env := preAuxEnv }
      throw e

end SynthLean
