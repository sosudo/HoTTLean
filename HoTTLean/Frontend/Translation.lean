import Qq
import HoTTLean.Syntax.Axioms
import HoTTLean.Frontend.Checked
import HoTTLean.Typechecker.Util

namespace SynthLean

open Qq Lean Meta

def traceClsTranslation : Name := `SynthLean.Translation

initialize
  registerTraceClass traceClsTranslation
  registerTraceClass (traceClsTranslation ++ `tp) (inherited := true)
  registerTraceClass (traceClsTranslation ++ `tm) (inherited := true)

structure Context where
  /-- The position of an `FVarId` is its de Bruijn index. -/
  bvars : List FVarId := []
  /-- Universe level parameters mapped to external `Nat` free variables. -/
  levelMap : NameMap Q(Nat) := {}
  /-- The ordinary (external) Lean environment. -/
  extEnv : Environment

/-- `TranslateM` computations run in the internal environment
(otherwise operations such as type inference on internal constants wouldn't work). -/
abbrev TranslateM := ReaderT Context MetaM

def TranslateM.run {α : Type} (x : TranslateM α) (extEnv : Environment)
    (levelMap : NameMap Q(Nat) := {}) : MetaM α :=
  ReaderT.run x { levelMap, extEnv }

def withBinder {α : Type} (x : Lean.Expr) (k : TranslateM α) : TranslateM α := do
  withReader (fun s => { s with bvars := x.fvarId! :: s.bvars }) k

/-- Translate a Lean `Level` into a `Nat` expression (possibly referencing `levelMap` fvars). -/
partial def levelToNatExpr (l : Level) : TranslateM Q(Nat) := do
  match l with
  | .zero => return q(0)
  | .succ l' =>
    let n ← levelToNatExpr l'
    let ⟨r, _⟩ ← simplifyNat q($n + 1)
    return r
  | .max l₁ l₂ =>
    let n₁ ← levelToNatExpr l₁
    let n₂ ← levelToNatExpr l₂
    let ⟨r, _⟩ ← simplifyNat q(max $n₁ $n₂)
    return r
  | .imax l₁ l₂ =>
    let n₁ ← levelToNatExpr l₁
    let n₂ ← levelToNatExpr l₂
    let ⟨r, _⟩ ← simplifyNat q(if $n₂ = 0 then 0 else max $n₁ $n₂)
    return r
  | .param p =>
    match (← read).levelMap.find? p with
    | some fv => return fv
    | none => throwError "unbound universe level parameter '{p}'"
  | .mvar _ => throwError "unexpected universe metavariable '{l}'"

/-- Extract the level `u` in `Sort u` as a `Nat` expression representing `u - 1`. -/
partial def getSortLevel (l : Level) : TranslateM Q(Nat) := do
  let ln := l.normalize
  match ln with
  | .succ l' => levelToNatExpr l'
  | .zero => throwError "unsupported universe{indentExpr <| .sort l}"
  | .max l₁ l₂ =>
    let n₁ ← getSortLevel l₁
    let n₂ ← getSortLevel l₂
    let ⟨r, _⟩ ← simplifyNat q(max $n₁ $n₂)
    return r
  | .imax l₁ l₂ =>
    let n₂ ← levelToNatExpr l₂
    match l₂.normalize with
    | .succ _ =>
      let n₁ ← getSortLevel l₁
      let n₂' ← getSortLevel l₂
      let ⟨r, _⟩ ← simplifyNat q(max $n₁ $n₂')
      return r
    | _ =>
      if !n₂.hasFVar then
        if let some v ← (Lean.Meta.evalNat (← Lean.Meta.whnf n₂)).run then
          if v > 0 then
            let n₁ ← getSortLevel l₁
            let n₂' ← getSortLevel l₂
            let ⟨r, _⟩ ← simplifyNat q(max $n₁ $n₂')
            return r
      throwError "unsupported universe level in{indentExpr <| .sort l}"
  | _ => throwError "unsupported universe level in{indentExpr <| .sort l}"

/-- Extract `k` from a `Nat` expression equal to `k + 1`. -/
private partial def predNatExpr (e : Q(Nat)) (ctx : Lean.Expr) : MetaM Q(Nat) := do
  match e with
  | ~q(.succ $k) => return k
  | ~q($k + 1) => return k
  | ~q(max $a $b) =>
    let a' ← predNatExpr a ctx
    let b' ← predNatExpr b ctx
    let ⟨r, _⟩ ← simplifyNat q(max $a' $b')
    return r
  | _ =>
    if !e.hasFVar then
      if let some (k + 1) ← Lean.Meta.evalNat (← Lean.Meta.whnf e) then
        return Lean.toExpr k
    let e' : Q(Nat) ← Lean.Meta.whnf e
    match e' with
    | ~q(Nat.succ $k) => return k
    | ~q(max $a $b) =>
      let a' ← predNatExpr a ctx
      let b' ← predNatExpr b ctx
      let ⟨r, _⟩ ← simplifyNat q(max $a' $b')
      return r
    | _ => throwError "type code should have level > 0{indentExpr ctx}"

/-- Syntactically check if a Lean expression should be handled by the type translator.
We use the term translator iff this returns `false`. -/
def isType : Lean.Expr → Bool
  | .mdata _ e => isType e
  | .sort .. | .forallE .. => true
  | _ => false

/-- Make the SynthLean term
`fun (A : Type l) (B : A → Type l') : Type (max l l') => code (Σ (El A) (El (B #0)))`. -/
def mkSigma {u : Level} (χ : Q(Type u)) (l l' : Q(Nat)) : Q(Expr $χ) :=
  q(.lam (.univ $l) <|
    .lam (.pi (.el <| .bvar 0) (.univ $l')) <|
      .code <|
        .sigma
          (.el <| .bvar 1)
          (.el <| .app (.univ $l') (.bvar 1) (.bvar 0)))

/-- Make the SynthLean term
`fun (A : Type l) (a b : A) : Type l => code (.Id a b)`. -/
def mkId {u : Level} (χ : Q(Type u)) (l : Q(Nat)) : Q(Expr $χ) :=
  q(.lam (.univ $l) <|
    .lam (.el <| .bvar 0) <|
      .lam (.el <| .bvar 1) <|
        .code <| .Id (.el <| .bvar 2) (.bvar 1) (.bvar 0))

mutual
/-- Completeness: if the argument is well-formed in Lean,
the output is well-typed in MLTT. -/
partial def translateAsTp (e : Lean.Expr) : TranslateM (Q(Nat) × Q(Expr Lean.Name)) := do
  Lean.withTraceNode (ε := Lean.Exception) (traceClsTranslation ++ `tp) (fun
    | .ok ⟨l, A⟩ => do
      let mA : MessageData ← withEnv (← read).extEnv <| addMessageContextPartial A
      return m!"✅️ {e} [{l}]⇒ {mA}"
    | .error _ => return m!"❌️ {e} ⇒ _") do
  if !isType e then
    let ⟨kp1, a⟩ ← translateAsTm e
    let l ← predNatExpr kp1 e
    return ⟨l, q(.el $a)⟩
  match e with
  | .mdata _ e => translateAsTp e
  | .sort l => do
    let n ← getSortLevel l
    let ⟨np1, _⟩ ← simplifyNat q($n + 1)
    return ⟨np1, q(.univ $n)⟩
  | .forallE _ A .. =>
    let ⟨l, A⟩ ← translateAsTp A
    let ⟨l', B⟩ ← forallBoundedTelescope e (some 1) fun xs B => do
      let #[x] := xs | throwError "internal error (forall tp)"
      withBinder x <| translateAsTp B
    let ⟨m, _⟩ ← simplifyNat q(max $l $l')
    return ⟨m, q(.pi $A $B)⟩
  | _ => throwError "internal error: should fail `isType`{indentExpr e}"

partial def translateAsTm (e : Lean.Expr) : TranslateM (Q(Nat) × Q(Expr Lean.Name)) := do
  Lean.withTraceNode (ε := Lean.Exception) (traceClsTranslation ++ `tm) (fun
    | .ok ⟨l, a⟩ => do
      let ma : MessageData ← withEnv (← read).extEnv <| addMessageContextPartial a
      return m!"✅️ {e} [{l}]⇒ {ma}"
    | .error _ => return m!"❌️ {e} ⇒ _") do
  if isType e then
    let ⟨l, A⟩ ← translateAsTp e
    let ⟨lp1, _⟩ ← simplifyNat q($l + 1)
    return ⟨lp1, q(.code $A)⟩
  match e with
  | .mdata _ e => translateAsTm e
  | .fvar f => do
    let eTp ← inferType e
    let .sort l ← inferType eTp | throwError "internal error (sort)"
    let n ← getSortLevel l
    match (← read).bvars.findIdx? (· == f) with
    | some i => return ⟨n, q(.bvar $i)⟩
    | none => throwError "unexpected fvar{indentExpr e}"
  | .lam _ A .. =>
    let ⟨l, A⟩ ← translateAsTp A
    let ⟨l', b⟩ ← lambdaBoundedTelescope e 1 fun xs b => do
      let #[x] := xs | throwError "internal error (lam tm)"
      withBinder x <| translateAsTm b
    let ⟨m, _⟩ ← simplifyNat q(max $l $l')
    return ⟨m, q(.lam $A $b)⟩
  | .app fn arg => do
    if e.isAppOfArity' ``sorryAx 3 then
      let #[A, _, _] := e.getAppArgs | throwError "internalError"
      -- Recent versions of Lean generate ``sorryAx (Name → ActualType) `«sourceLocation»``.
      -- We translate it to the universe-polymorphic `SynthLean.sorryAx` axiom schema.
      let ⟨l, A⟩ ← forallBoundedTelescope A (some 1) fun xs A' => do
        let #[x] := xs | throwError "internal error (sorryAx)"
        let tp ← inferType x
        if !(← isDefEq tp q(Lean.Name)) then
          throwError "unexpected type of sorryAx{Lean.indentExpr A}"
        translateAsTp A'
      let name : Q(Lean.Name) := q(Lean.Name.mkNum `sorryAx $l)
      return ⟨l,
        q(.app (.el <| .bvar 0)
          (.ax $name (.pi (.univ $l) (.el <| .bvar 0)))
          (.code $A))⟩
    if e.isAppOfArity' ``Sigma.mk 4 then
      let #[_, B, f, s] := e.getAppArgs | throwError "internal error"
      let ⟨l', B⟩ ← lambdaBoundedTelescope B 1 fun xs B => do
        let #[x] := xs | throwError "internal error (Sigma.mk)"
        withBinder x <| translateAsTp B
      let ⟨l, f⟩ ← translateAsTm f
      let ⟨_, s⟩ ← translateAsTm s
      let ⟨m, _⟩ ← simplifyNat q(max $l $l')
      return ⟨m, q(.pair $B $f $s)⟩
    if e.isAppOfArity' ``Sigma.fst 3 then
      let #[A, B, p] := e.getAppArgs | throwError "internal error"
      let ⟨l, A⟩ ← translateAsTp A
      let ⟨_, B⟩ ← lambdaBoundedTelescope B 1 fun xs B => do
        let #[x] := xs | throwError "internal error (Sigma.fst)"
        withBinder x <| translateAsTp B
      let ⟨_, p⟩ ← translateAsTm p
      return ⟨l, q(.fst $A $B $p)⟩
    if e.isAppOfArity' ``Sigma.snd 3 then
      let #[A, B, p] := e.getAppArgs | throwError "internal error"
      let ⟨_, A⟩ ← translateAsTp A
      let ⟨l', B⟩ ← lambdaBoundedTelescope B 1 fun xs B => do
        let #[x] := xs | throwError "internal error (Sigma.snd)"
        withBinder x <| translateAsTp B
      let ⟨_, p⟩ ← translateAsTm p
      return ⟨l', q(.snd $A $B $p)⟩
    -- Defined in `HoTTLean.Prelude`.
    if e.isAppOfArity' `Identity.refl 2 then
      let #[_, a] := e.getAppArgs | throwError "internal error (Id.refl)"
      let ⟨l, a⟩ ← translateAsTm a
      return ⟨l, q(.refl $a)⟩
    if e.isAppOfArity' `Identity.rec 6 then
      let #[_, a, M, r, b, h] := e.getAppArgs | throwError "internal error (Id.rec)"
      let ⟨_, a⟩ ← translateAsTm a
      let ⟨l', M⟩ ← lambdaBoundedTelescope M 2 fun xs M => do
        let #[x, h] := xs | throwError "internal error (Id.rec motive)"
        withBinder x <| withBinder h <| translateAsTp M
      let ⟨_, r⟩ ← translateAsTm r
      let ⟨_, b⟩ ← translateAsTm b
      let ⟨_, h⟩ ← translateAsTm h
      return ⟨l', q(.idRec $a $M $r $b $h)⟩
    let fnTp ← inferType fn
    let ⟨_, fn⟩ ← translateAsTm fn
    let ⟨_, arg⟩ ← translateAsTm arg
    let ⟨l', B⟩ ← forallBoundedTelescope fnTp (some 1) fun xs B => do
      let #[x] := xs | throwError "internal error (app tm)"
      withBinder x <| translateAsTp B
    return ⟨l', q(.app $B $fn $arg)⟩
  | .const ``Sigma [l, l'] =>
    let nl ← getSortLevel l.succ
    let nl' ← getSortLevel l'.succ
    let ⟨mp1, _⟩ ← simplifyNat q((max $nl $nl') + 1)
    return ⟨mp1, mkSigma q(Name) nl nl'⟩
  | .const `Identity [l] =>
    let nl ← getSortLevel l.succ
    let ⟨lp1, _⟩ ← simplifyNat q($nl + 1)
    return ⟨lp1, mkId q(Name) nl⟩
  | .const nm ls =>
    let eTp ← inferType e
    let .sort l ← inferType eTp | throwError "internal error (sort)"
    let n ← getSortLevel l
    let levelArgs ← ls.mapM levelToNatExpr
    -- We translate internal constants to projections from external constants,
    -- applying any universe level parameters as `Nat` arguments.
    let ci ← getConstInfo nm
    withEnv (← read).extEnv do
      let applied := mkAppN (.const nm []) levelArgs.toArray
      match ci with
      | .defnInfo _ => return ⟨n, ← mkAppM ``CheckedDef.val #[applied]⟩
      | .axiomInfo _ => return ⟨n, ← mkAppM ``CheckedAx.val #[applied]⟩
      | _ => throwError "unsupported constant (not a `def` or an `axiom`){indentExpr e}"
  | e => throwError "unsupported term{indentExpr e}"

end

end SynthLean
