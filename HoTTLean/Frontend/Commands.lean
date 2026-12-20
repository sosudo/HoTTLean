import Lean
import Qq
import HoTTLean.Typechecker.Synth
import HoTTLean.Frontend.EnvExt
import HoTTLean.Frontend.Translation

namespace SynthLean

open Lean Elab Command
open Qq

def envDiff (old new : Environment) : Array ConstantInfo := Id.run do
  let mut ret := #[]
  for (c, i) in new.constants.map₂ do
    if old.constants.map₂.contains c then continue
    if c.isInternal then continue
    ret := ret.push i
  return ret

/-- Compute the `uMax` bound of an `Axioms` expression without unfolding `max`. -/
partial def getAxiomsUMaxM (E : Q(Axioms Name)) : TypecheckerM Q(Nat) := do
  match viewAxioms E with
  | .empty u _ =>
    let ⟨u', _⟩ ← simplifyNatM u
    return u'
  | .snoc E' _ _ _ _ _ => getAxiomsUMaxM E'
  | .withUMax E' u _ =>
    let u' ← getAxiomsUMaxM E'
    let ⟨r, _⟩ ← simplifyNatM q(max $u' $u)
    return r
  | .other =>
    if E.isAppOfArity ``CheckedAx.snocAxioms 3 then
      let E' : Q(Axioms Name) ← Lean.Meta.unfoldDefinition E
      getAxiomsUMaxM E'
    else
      return q(($E).uMax)

partial def getAxiomsUMax (E : Q(Axioms Name)) : MetaM Q(Nat) :=
  TypecheckerM.run (getAxiomsUMaxM E)

/-- Compute a sufficient `uMax` bound for a translated `SynthLean.Expr`,
handling `CheckedDef.val` and `CheckedAx.val` via their `Axioms.uMax`. -/
partial def exprUnivMaxM (e : Q(Expr Name)) : TypecheckerM Q(Nat) := do
  match e with
  | ~q(.univ $l) =>
    let ⟨r, _⟩ ← simplifyNatM q($l + 1); return r
  | ~q(.code $A) =>
    let u ← exprUnivMaxM A
    let ⟨r, _⟩ ← simplifyNatM q($u + 1); return r
  | ~q(.ax _ $A) | ~q(.el $A) | ~q(.refl $A) => exprUnivMaxM A
  | ~q(.bvar _) => return q(0)
  | ~q(.pi $A $B) | ~q(.sigma $A $B) | ~q(.lam $A $B) =>
    let u₁ ← exprUnivMaxM A
    let u₂ ← exprUnivMaxM B
    let ⟨r, _⟩ ← simplifyNatM q(max $u₁ $u₂); return r
  | ~q(.app $B $f $a) | ~q(.pair $B $f $a) | ~q(.fst $B $f $a) | ~q(.snd $B $f $a)
  | ~q(.Id $B $f $a) =>
    let u₁ ← exprUnivMaxM B
    let u₂ ← exprUnivMaxM f
    let u₃ ← exprUnivMaxM a
    let ⟨r₁, _⟩ ← simplifyNatM q(max $u₂ $u₃)
    let ⟨r, _⟩ ← simplifyNatM q(max $u₁ $r₁); return r
  | ~q(.idRec $t $M $r $u $h) =>
    let mut acc ← exprUnivMaxM t
    for x in #[M, r, u, h] do
      let ux ← exprUnivMaxM x
      let ⟨m, _⟩ ← simplifyNatM q(max $acc $ux)
      acc := m
    return acc
  | ~q(@CheckedDef.val _ $E' _) =>
    getAxiomsUMaxM E'
  | ~q(@CheckedAx.val _ $E' $ax) =>
    let u₁ ← getAxiomsUMaxM E'
    let axL : Q(Nat) ← match ← reduceAxProj? q(($ax).l) with
      | some lE => pure lE
      | none => pure q(($ax).l)
    let ⟨r, _⟩ ← simplifyNatM q(max $u₁ $axL)
    return r
  | _ => return q(0)

partial def exprUnivMax (e : Q(Expr Name)) : MetaM Q(Nat) :=
  TypecheckerM.run (exprUnivMaxM e)

private partial def peelPolyName (cur : Lean.Expr) (acc : List Lean.Expr) :
    MetaM (Option (Name × List Lean.Expr)) := do
  if cur.isAppOfArity ``Lean.Name.mkNum 2 then
    let args := cur.getAppArgs
    peelPolyName args[0]! (args[1]! :: acc)
  else if cur.isAppOfArity ``Lean.Name.num 2 then
    let args := cur.getAppArgs
    peelPolyName args[0]! (args[1]! :: acc)
  else
    match ← decodeNameExpr? cur with
    | some base => return some (base, acc)
    | none => return none

/-- Reconstruct a `CheckedAx` term from an axiom entry name (such as `sorryAx` or a
polymorphic/monomorphic user axiom). -/
private def axExprOfName (c : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let some (base, args) ← peelPolyName c [] | return none
  if base == `sorryAx && args.length == 1 then
    return some (mkApp (.const `SynthLean.sorryAx []) args[0]!)
  if (← getEnv).contains base then
    return some (mkAppN (.const base []) args.toArray)
  return none

private partial def collectAxDepsFromAxioms (E : Q(Axioms Name)) (acc : Array Lean.Expr)
    (uMax : Q(Nat)) : TypecheckerM (Array Lean.Expr × Q(Nat)) := do
  match viewAxioms E with
  | .empty u _ =>
    let ⟨m, _⟩ ← simplifyNatM q(max $uMax $u)
    return (acc, m)
  | .withUMax E' u _ =>
    let ⟨m, _⟩ ← simplifyNatM q(max $uMax $u)
    collectAxDepsFromAxioms E' acc m
  | .snoc E' _ c _ _ _ =>
    let (acc, uMax) ← collectAxDepsFromAxioms E' acc uMax
    if let some ax ← axExprOfName c then
      let acc := if acc.any (fun x => x == ax) then acc else acc.push ax
      return (acc, uMax)
    return (acc, uMax)
  | .other =>
    if E.isAppOfArity ``CheckedAx.snocAxioms 3 then
      let E' : Q(Axioms Name) ← Lean.Meta.unfoldDefinition E
      collectAxDepsFromAxioms E' acc uMax
    else
      return (acc, uMax)

/-- Collect all `CheckedAx` terms referenced (directly or transitively through `CheckedDef`
and `CheckedAx` environments) in a translated `SynthLean.Expr`, in dependency order. -/
private partial def collectAxDeps (e : Lean.Expr) (acc : Array Lean.Expr)
    (uMax : Q(Nat)) : TypecheckerM (Array Lean.Expr × Q(Nat)) := do
  if e.isAppOfArity ``CheckedDef.val 3 then
    let args := e.getAppArgs
    let axE : Q(Axioms Name) := args[1]!
    return ← collectAxDepsFromAxioms axE acc uMax
  if e.isAppOfArity ``CheckedAx.val 3 then
    let args := e.getAppArgs
    let axE : Q(Axioms Name) := args[1]!
    let ax := args[2]!
    let (acc, uMax) ← collectAxDepsFromAxioms axE acc uMax
    let acc := if acc.any (fun x => x == ax) then acc else acc.push ax
    return (acc, uMax)
  if e.isAppOfArity ``Expr.ax 3 then
    let args := e.getAppArgs
    let c := args[1]!
    let A := args[2]!
    let (acc, uMax) ← collectAxDeps A acc uMax
    if let some ax ← axExprOfName c then
      let acc := if acc.any (fun x => x == ax) then acc else acc.push ax
      return (acc, uMax)
    return (acc, uMax)
  match e with
  | .app f a =>
    let (acc, uMax) ← collectAxDeps f acc uMax
    collectAxDeps a acc uMax
  | _ => return (acc, uMax)

/-- Prove compatibility `∀ p, E c = some p → p.val = (A, l)` when `c` may collide
with an incomparable symbolic instantiation of the same polymorphic axiom schema. -/
private partial def proveSnocCompat (E : Q(Axioms Name)) (c : Q(Name))
    (A : Q(Expr Name)) (l : Q(Nat)) :
    TypecheckerM (Option Q(∀ p, $E $c = some p → p.val = ($A, $l))) := do
  match viewAxioms E with
  | .empty _ _ =>
    return some q(fun _ hp => nomatch hp)
  | .withUMax E' _ _ =>
    match ← proveSnocCompat E' c A l with
    | some pf => return some q($pf)
    | none => return none
  | .snoc E' l' c' A' A'_cl _ =>
    let some htail ← proveSnocCompat E' c A l | return none
    let some hhead ← proveCompatEqM c c' A' A l' l | return none
    return some q(fun p hp =>
      by_cases (p := $c = $c')
        (fun h =>
          have h1 : some (⟨($A', $l'), $A'_cl⟩ : { Al : Expr Name × Nat // Al.1.isClosed }) =
            some p := (ite_eq_left h).symm.trans hp
          have h2 : ($A', $l') = p.val := congrArg Subtype.val (Option.some.inj h1)
          have h3 := $hhead h
          h2.symm.trans (Prod.ext h3.1 h3.2))
        (fun h => $htail p ((ite_eq_right h).symm.trans hp)))
  | .other =>
    if E.isAppOfArity ``CheckedAx.snocAxioms 3 then
      let E' : Q(Axioms Name) ← Lean.Meta.unfoldDefinition E
      let eq ← assertDefEqQ q($E') q($E)
      have : $E' =Q $E := eq.down
      match ← proveSnocCompat E' c A l with
      | some pf => return some q($pf)
      | none => return none
    return none

/-- Extract canonical `(l, name, tp)` from a `CheckedAx` expression without unfolding
symbolic `max`, `+ 1`, or `Expr` subterms. -/
private def reduceAxFields (obj : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let some s ← Lean.Meta.unfoldDefinition? obj | return none
  let s ← Lean.Meta.whnfCore s
  if s.isAppOfArity ``CheckedAx.mk 8 then
    let args := s.getAppArgs
    return some (args[4]!, args[2]!, args[5]!)
  return none

/-- Build the axiom environment `E` (and proof `E.Wf`) for a translated type `T`
and optional translated value `t`, computing `E.uMax` automatically from `l`, `T`, `t`,
and all referenced axioms/definitions. -/
def computeAxiomsM (l : Q(Nat)) (T : Q(Expr Name)) (t : Option Q(Expr Name)) :
    TypecheckerM ((E : Q(Axioms Name)) × Q(($E).Wf)) := do
  let uT ← exprUnivMaxM T
  let ⟨u0, _⟩ ← simplifyNatM q(max $l $uT)
  let u0 ← match t with
    | some tv =>
      let ut ← exprUnivMaxM tv
      let ⟨m, _⟩ ← simplifyNatM q(max $u0 $ut)
      pure m
    | none => pure u0
  let (axList, uMax) ← collectAxDeps T #[] u0
  let (axList, uMax) ← match t with
    | some tv => collectAxDeps tv axList uMax
    | none => pure (axList, uMax)
  let mut E : Q(Axioms Name) := q(Axioms.empty Name $uMax)
  let mut Ewf : Q(($E).Wf) := q(Axioms.empty_wf Name $uMax)
  for axExpr in axList do
    let axTpExpr ← Meta.inferType axExpr
    if !axTpExpr.isAppOfArity' ``CheckedAx 2 then
      throwError "checked axiom has unexpected type{indentExpr axTpExpr}"
    let #[_, axE] := axTpExpr.getAppArgs | throwError "internal error"
    have axE : Q(Axioms Name) := axE
    have ax : Q(CheckedAx $axE) := axExpr
    let (axLRaw, axName, axTp) : Q(Nat) × Q(Name) × Q(Expr Name) ←
      match ← reduceAxFields axExpr with
      | some (lE, nE, tE) => pure (lE, nE, tE)
      | none => pure (q(($ax).l), q(($ax).name), q(($ax).tp))
    let eqL ← assertDefEqQ q($axLRaw) q(($ax).l)
    have : $axLRaw =Q ($ax).l := eqL.down
    let ⟨axL, haxL⟩ ← simplifyNatM axLRaw
    let eqN ← assertDefEqQ q($axName) q(($ax).name)
    have : $axName =Q ($ax).name := eqN.down
    let eqT ← assertDefEqQ q($axTp) q(($ax).tp)
    have : $axTp =Q ($ax).tp := eqT.down
    have E' : Q(Axioms Name) := E
    have Ewf' : Q(($E').Wf) := Ewf
    let lk ← try
        some <$> lookupAxiomM q($E') axName
      catch _ =>
        pure none
    match lk with
    | some (.inl _) => continue
    | some (.inr get_name) =>
      let le ← checkAxiomsLeM q($axE) q($E')
      let axCl : Q(($axTp).isClosed) := q(($ax).wf_tp.isClosed)
      let axWfRaw : Q(WfTp $E' [] $axLRaw $axTp) := q(($ax).wf_tp.of_axioms_le $le)
      let axWf : Q(WfTp $E' [] $axL $axTp) := q($haxL ▸ $axWfRaw)
      let E'' : Q(Axioms Name) := q(($E').snoc $axL $axName $axTp $axCl)
      let Ewf'' : Q(($E'').Wf) := q(($Ewf').snoc $axName $axWf $get_name)
      E := E''
      Ewf := Ewf''
    | none =>
      let some hcompat ← proveSnocCompat q($E') axName axTp axL
        | throwError "could not add axiom '{axExpr}' to environment{indentExpr E'}"
      let le ← checkAxiomsLeM q($axE) q($E')
      let axCl : Q(($axTp).isClosed) := q(($ax).wf_tp.isClosed)
      let axWfRaw : Q(WfTp $E' [] $axLRaw $axTp) := q(($ax).wf_tp.of_axioms_le $le)
      let axWf : Q(WfTp $E' [] $axL $axTp) := q($haxL ▸ $axWfRaw)
      let E'' : Q(Axioms Name) := q(($E').snoc $axL $axName $axTp $axCl)
      let Ewf'' : Q(($E'').Wf) := q(($Ewf').snoc_of_eq $axName $axWf $hcompat)
      E := E''
      Ewf := Ewf''
  return ⟨E, Ewf⟩

def computeAxioms (l : Q(Nat)) (T : Q(Expr Name)) (t : Option Q(Expr Name)) :
    MetaM ((E : Q(Axioms Name)) × Q(($E).Wf)) :=
  TypecheckerM.run (computeAxiomsM l T t)

private def mkAxNameExpr (base : Name) (uFVars : Array Lean.Expr) : Q(Name) :=
  uFVars.foldl (fun (acc : Q(Name)) fv =>
    let u : Q(Nat) := fv
    q(Lean.Name.mkNum $acc $u)) (toExpr base)

/-- Add an axiom `ci` defined in environment `thyEnv`
to the Lean environment as a `CheckedAx` (or a schematic function `(u₁ ... : Nat) → CheckedAx ...`
when `ci.levelParams` is non-empty). -/
def addCheckedAx (thyEnv : Environment) (ci : AxiomVal)
    (baseName : Name := ci.name) : MetaM Unit := do
  let env ← getEnv
  let decls := ci.levelParams.toArray.map fun p =>
    (p, BinderInfo.default, fun (_ : Array Lean.Expr) => pure q(Nat))
  Meta.withLocalDecls decls fun uFVars => do
    let levelMap : NameMap Q(Nat) :=
      (ci.levelParams.zip uFVars.toList).foldl (fun m (p, fv) => m.insert p fv) {}
    let (l, T) ← withEnv thyEnv do
      try translateAsTp ci.type |>.run env levelMap
      catch e =>
        throwError "failed to translate type{Lean.indentExpr ci.type}\nerror: {e.toMessageData}"

    let (axioms, value) ← TypecheckerM.run do
      let ⟨axioms, wf_axioms⟩ ← computeAxiomsM l T none
      have name : Q(Name) := mkAxNameExpr baseName uFVars
      let .inr h_get_name ← lookupAxiomM q($axioms) q($name)
        | throwError "internal error: axiom '{ci.name}' has already been added, \
          but elaboration succeeded"
      let Twf ← checkTp q($axioms) q($wf_axioms) q([]) q($l) q($T)
      let ⟨vT, vTeq⟩ ← evalTpId q(show TpEnv Lean.Name from []) q($T)
      let val : Q(CheckedAx $axioms) := q(
        { name := $name
          get_name := $h_get_name
          l := $l
          tp := $T
          nfTp := $vT
          wf_nfTp := $vTeq .nil <| $Twf .nil
        }
      )
      return (axioms, val)
    let type ← Meta.mkForallFVars uFVars q(CheckedAx $axioms)
    let val ← Meta.mkLambdaFVars uFVars value

    addDecl <| .defnDecl {
      name := ci.name
      levelParams := []
      type := type
      value := ShareCommon.shareCommon' val
      hints := .regular 0
      safety := .safe
    }

/-- Add a definition `ci` defined in environment `thyEnv`
to the Lean environment as a `CheckedDef` (or a schematic function
`(u₁ ... : Nat) → CheckedDef ...` when `ci.levelParams` is non-empty). -/
def addCheckedDef (thyEnv : Environment) (ci : DefinitionVal) : MetaM Unit := do
  let env ← getEnv
  let decls := ci.levelParams.toArray.map fun p =>
    (p, BinderInfo.default, fun (_ : Array Lean.Expr) => pure q(Nat))
  Meta.withLocalDecls decls fun uFVars => do
    let levelMap : NameMap Q(Nat) :=
      (ci.levelParams.zip uFVars.toList).foldl (fun m (p, fv) => m.insert p fv) {}
    let (l, T) ← withEnv thyEnv do
      try translateAsTp ci.type |>.run env levelMap
      catch e =>
        throwError "failed to translate type{Lean.indentExpr ci.type}\nerror: {e.toMessageData}"
    let (k, t) ← withEnv thyEnv do
      try translateAsTm ci.value |>.run env levelMap
      catch e =>
        throwError "failed to translate term{Lean.indentExpr ci.value}\nerror: {e.toMessageData}"
    let _ ← equateNat l k

    let (axioms, value) ← TypecheckerM.run do
      let ⟨axioms, wf_axioms⟩ ← computeAxiomsM l T (some t)
      let Twf ← checkTp q($axioms) q($wf_axioms) q([]) q($l) q($T)
      let ⟨vT, vTeq⟩ ← evalTpId q(show TpEnv Lean.Name from []) q($T)
      let twf ← checkTm q($axioms) q($wf_axioms) q([]) q($l) q($vT) q($t)
      let val : Q(CheckedDef $axioms) := q(
        let hwf_nfTp := $vTeq .nil <| $Twf .nil
        { l := $l
          tp := $T
          nfTp := $vT
          wf_nfTp := hwf_nfTp
          val := $t
          wf_val := $twf .nil hwf_nfTp
        }
      )
      return (axioms, val)
    let type ← Meta.mkForallFVars uFVars q(CheckedDef $axioms)
    let val ← Meta.mkLambdaFVars uFVars value

    addDecl <| .defnDecl {
      name := ci.name
      levelParams := []
      type := type
      /- The kernel does not max-share terms before checking them,
      and our tactics are currently bad at producing highly shared terms.
      Maximal sharing improves checking time asymptotically on some benchmarks (`bench.samplers.id`)
      and by a constant factor on others (`bench.samplers.fn`). -/
      value := ShareCommon.shareCommon' val
      hints := .regular 0
      safety := .safe
    }

def elabAxiom (thyNm : Name) (stx : Syntax) : CommandElabM Unit := do
  let thyData ← getTheoryData thyNm
  let thyEnv' ← withEnv thyData.env do Command.elabDeclaration stx; getEnv
  if ← MonadLog.hasErrors then
    return
  setTheoryData thyNm { thyData with env := thyEnv' }
  let diff := envDiff thyData.env thyEnv'
  let #[.axiomInfo i] := diff
    | throwError "expected exactly one axiom, got {diff.size}:\
      {Lean.indentD ""}{diff.map (·.name)}"
  saveShallowTheoryConst thyNm (.axiomInfo i)
  Command.liftTermElabM <| addCheckedAx thyEnv' i

def elabDeclaration (thyNm : Name) (stx : Syntax) : CommandElabM Unit := do
  let thyData ← getTheoryData thyNm
  let thyEnv' ← withEnv thyData.env do Command.elabDeclaration stx; getEnv
  if ← MonadLog.hasErrors then
    return
  setTheoryData thyNm { thyData with env := thyEnv' }
  let diff := envDiff thyData.env thyEnv'
  let #[.defnInfo i] := diff
    | throwError "expected exactly one definition, got {diff.size}:\
      {Lean.indentD ""}{diff.map (·.name)}"
  saveShallowTheoryConst thyNm (.defnInfo i)
  Command.liftTermElabM <| addCheckedDef thyEnv' i

/-- Declare a new SynthLean theory with the given name.
Theories start off with no axioms or definitions.
You can add these using `<theory> def` and `<theory> axiom`,
where `<theory>` is your chosen name. -/
elab "declare_theory " thy:ident : command => do
  let thyNm := thy.getId
  saveTheoryDecl thyNm
  let pre : TSyntax `str := quote s!"{thyNm} "
  -- Bug: `command` written directly inside the quotation is hygienized,
  -- and then the quoted command fails to run.
  let cmdId : Ident := mkIdent `command
  elabCommand <| ← `(command|
    -- TODO: this makes `thyNm` a keyword token; not great?
    elab $pre:str cmd:command : $cmdId:ident => do
      match cmd.raw[0].getKind with
      | `«#check» | `«#print» =>
        let thyData ← getTheoryData $(quote thyNm)
        withEnv thyData.env <| elabCommand cmd
        return
      | _ => pure ()

      match cmd.raw[1].getKind with
      | ``Parser.Command.definition => elabDeclaration $(quote thyNm) cmd
      | ``Parser.Command.axiom => elabAxiom $(quote thyNm) cmd
      | _ => throwError "unhandled command:{indentD cmd}"
  )

-- Reflect universe-polymorphic definitions and axioms from the prelude as `Checked*` schemas.
run_meta do
  let thyData ← mkInitTheoryData default default
  let addAx (nm : Name) (baseName : Name := nm) := do
    let .axiomInfo i ← withEnv thyData.env <| getConstInfo nm | throwError "internal error"
    addCheckedAx thyData.env i baseName
  let addDef (nm : Name) := do
    let .defnInfo i ← withEnv thyData.env <| getConstInfo nm | throwError "internal error"
    addCheckedDef thyData.env i
  addDef `Identity.rfl
  addDef `Identity.symm
  addDef `Identity.trans
  addAx `SynthLean.sorryAx `sorryAx

end SynthLean
