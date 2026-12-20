import Qq

import HoTTLean.Syntax.Synth
import HoTTLean.Typechecker.ValueInversion
import HoTTLean.Typechecker.Util
import HoTTLean.Typechecker.Cache

/-! ## Evaluation -/

namespace SynthLean
open Qq

-- Qq bug: shadowing by `u : Q(Expr)` below causes 'unbound level param' errors.
variable {_u : Lean.Level} {χ : Q(Type _u)}

/-- Fast check whether `e` is already a syntactic `Expr` type constructor. -/
def isExprTpCtor (e : Lean.Expr) : Bool :=
  e.isAppOfArity ``Expr.pi 3 || e.isAppOfArity ``Expr.sigma 3 ||
  e.isAppOfArity ``Expr.Id 4 || e.isAppOfArity ``Expr.el 2 ||
  e.isAppOfArity ``Expr.univ 2

/-- Fast check whether `e` is already a syntactic `Expr` term constructor. -/
def isExprTmCtor (e : Lean.Expr) : Bool :=
  e.isAppOfArity ``Expr.ax 3 || e.isAppOfArity ``Expr.bvar 2 ||
  e.isAppOfArity ``Expr.lam 3 || e.isAppOfArity ``Expr.app 4 ||
  e.isAppOfArity ``Expr.pair 4 || e.isAppOfArity ``Expr.fst 4 ||
  e.isAppOfArity ``Expr.snd 4 || e.isAppOfArity ``Expr.refl 2 ||
  e.isAppOfArity ``Expr.idRec 6 || e.isAppOfArity ``Expr.code 2

/-- Fast check whether `v` is already a syntactic `Val` type constructor. -/
def isValTpCtor (v : Lean.Expr) : Bool :=
  v.isAppOfArity ``Val.pi 5 || v.isAppOfArity ``Val.sigma 5 ||
  v.isAppOfArity ``Val.Id 5 || v.isAppOfArity ``Val.univ 2 ||
  v.isAppOfArity ``Val.el 2

/-- Cached `simplifyNat` scoped to the current `TypecheckerM` run. -/
def simplifyNatM (e : Q(Nat)) : TypecheckerM ((r : Q(Nat)) × Q($e = $r)) := do
  let key : Lean.ExprStructEq := ⟨e⟩
  if let some (r, pf) := (← get).simplifyNat[key]? then return ⟨r, pf⟩
  let res ← simplifyNat e
  modify fun st => { st with simplifyNat := st.simplifyNat.insert key (res.1, res.2) }
  return res

/-- Cached `proveLeMax?` scoped to the current `TypecheckerM` run. -/
def proveLeMaxM? (a b : Q(Nat)) : TypecheckerM (Option Q($a ≤ $b)) := do
  let key := (⟨a⟩, ⟨b⟩)
  if let some res := (← get).proveLeMax?[key]? then return res
  let res ← proveLeMax? a b
  modify fun st => { st with proveLeMax? := st.proveLeMax?.insert key res }
  return res

/-- Cached `equateNat` scoped to the current `TypecheckerM` run. -/
def equateNatM (n m : Q(Nat)) : TypecheckerM Q($n = $m) := do
  if n == m then
    return ← Lean.Meta.mkEqRefl n
  let key := (⟨n⟩, ⟨m⟩)
  if let some pf := (← get).equateNat[key]? then return pf
  let pf ← equateNat n m
  modify fun st => { st with equateNat := st.equateNat.insert key pf }
  return pf

/-- Cached `ltNat` scoped to the current `TypecheckerM` run. -/
def ltNatM (n m : Q(Nat)) : TypecheckerM Q($n < $m) := do
  let key := (⟨n⟩, ⟨m⟩)
  if let some pf := (← get).ltNat[key]? then return pf
  let pf ← ltNat n m
  modify fun st => { st with ltNat := st.ltNat.insert key pf }
  return pf

/-- Cached `leNat` scoped to the current `TypecheckerM` run. -/
def leNatM (n m : Q(Nat)) : TypecheckerM Q($n ≤ $m) := do
  if n == m then
    have : $n =Q $m := .unsafeIntro
    return q(Nat.le_refl $n)
  let key := (⟨n⟩, ⟨m⟩)
  if let some pf := (← get).leNat[key]? then return pf
  let pf ← leNat n m
  modify fun st => { st with leNat := st.leNat.insert key pf }
  return pf

private theorem list_nat_getD_congr {l₁ l₂ : List Nat} (i : Nat) (h : l₁ = l₂) :
    l₁[i]?.getD default = l₂[i]?.getD default :=
  h ▸ rfl

private theorem list_nat_getD_zero (x : Nat) (xs : List Nat) :
    (x :: xs)[0]?.getD default = x :=
  rfl

private theorem list_nat_getD_succ (x : Nat) (xs : List Nat) (n : Nat) :
    (x :: xs)[n + 1]?.getD default = xs[n]?.getD default :=
  rfl

/-- Compute the length of a `List` expression structurally from `cons`/`nil`/`TpEnv.toEnv`. -/
private partial def evalValListLen? (e : Lean.Expr) : Option Nat :=
  if e.isAppOfArity ``List.nil 1 then some 0
  else if e.isAppOfArity ``List.cons 3 then
    (evalValListLen? e.getAppArgs[2]!).map (· + 1)
  else if e.isAppOfArity ``TpEnv.toEnv 2 then
    evalValListLen? e.getAppArgs[1]!
  else none

/-- Structurally index `n` into a `List (Val χ)` built from `cons` / `TpEnv.toEnv`
without calling `Lean.Meta.whnf` or `GetElem?` typeclass inference. -/
private partial def evalValListGet? (env : Q(List (Val $χ))) (n : Nat) : Option Q(Val $χ) :=
  if env.isAppOfArity ``List.cons 3 then
    let args := env.getAppArgs
    match n with
    | 0 => some args[1]!
    | n' + 1 => evalValListGet? args[2]! n'
  else if env.isAppOfArity ``TpEnv.toEnv 2 then
    let vΓ := env.getAppArgs[1]!
    if vΓ.isAppOfArity ``List.cons 3 then
      let cargs := vΓ.getAppArgs
      let hd := cargs[1]!
      let tl := cargs[2]!
      match n with
      | 0 =>
        if hd.isAppOfArity ``Prod.mk 4 then
          if let some tlLen := evalValListLen? tl then
            let vA : Q(Val $χ) := hd.getAppArgs[2]!
            let idxE : Q(Nat) := Lean.mkNatLit tlLen
            some q(.neut (.bvar $idxE) $vA)
          else none
        else none
      | n' + 1 =>
        let tlEnv : Q(List (Val $χ)) := Lean.mkApp2 env.getAppFn env.getAppArgs[0]! tl
        evalValListGet? tlEnv n'
    else none
  else none

/-- Reduce a `List Nat` expression built from `cons`/`nil`/`TpEnv.toLvls` into its elements
without unfolding symbolic `Nat` entries. -/
private partial def evalNatListHead (lvls : Q(List Nat)) :
    Lean.MetaM (Option ((x : Q(Nat)) × (xs : Q(List Nat)) × Q($lvls = $x :: $xs))) := do
  match lvls with
  | ~q($x :: $xs) => return some ⟨x, xs, q(rfl)⟩
  | _ =>
    if lvls.isAppOfArity ``TpEnv.toLvls 2 then
      let args := lvls.getAppArgs
      let vΓ := args[1]!
      if vΓ.isAppOfArity ``List.cons 3 then
        let cargs := vΓ.getAppArgs
        let hd := cargs[1]!
        let tl := cargs[2]!
        if hd.isAppOfArity ``Prod.mk 4 then
          let xRaw := hd.getAppArgs[3]!
          let xsRaw := Lean.mkApp2 lvls.getAppFn args[0]! tl
          have x : Q(Nat) := xRaw
          have xs : Q(List Nat) := xsRaw
          have : $lvls =Q $x :: $xs := .unsafeIntro
          return some ⟨x, xs, q(rfl)⟩
    let lvls' : Q(List Nat) ← Lean.Meta.whnfCore lvls
    match lvls' with
    | ~q($x :: $xs) =>
      have : $lvls' =Q $lvls := .unsafeIntro
      return some ⟨x, xs, q(rfl)⟩
    | _ =>
      if let some lvls'' ← Lean.Meta.unfoldDefinition? lvls' then
        let lvls''' : Q(List Nat) ← Lean.Meta.whnfCore lvls''
        match lvls''' with
        | ~q($x :: $xs) =>
          have : $lvls''' =Q $lvls := .unsafeIntro
          return some ⟨x, xs, q(rfl)⟩
        | _ => return none
      else return none

private partial def evalNatListGetDGoM (cur : Q(List Nat)) (n : Nat) (lit : Q(Nat))
    (useCache : Bool) :
    TypecheckerM ((r : Q(Nat)) × Q(($cur)[$lit]?.getD default = $r)) := do
  match ← evalNatListHead cur with
  | some ⟨x, xs, h⟩ =>
    match n with
    | 0 =>
      have : $lit =Q 0 := .unsafeIntro
      let ⟨r, hr⟩ ← if useCache then simplifyNatM x else simplifyNat x
      let consE := Lean.mkApp3 (.const ``List.cons [.zero]) (Lean.mkConst ``Nat) x xs
      let h0 := Lean.mkApp4 (.const ``list_nat_getD_congr []) cur consE lit h
      let h1 := Lean.mkApp2 (.const ``list_nat_getD_zero []) x xs
      let htot ← Lean.Meta.mkEqTrans (← Lean.Meta.mkEqTrans h0 h1) hr
      return ⟨r, htot⟩
    | n' + 1 =>
      let lit' : Q(Nat) := Lean.mkNatLit n'
      let ⟨r, hr⟩ ← evalNatListGetDGoM xs n' lit' useCache
      let consE := Lean.mkApp3 (.const ``List.cons [.zero]) (Lean.mkConst ``Nat) x xs
      let h0 := Lean.mkApp4 (.const ``list_nat_getD_congr []) cur consE lit h
      let h1 := Lean.mkApp3 (.const ``list_nat_getD_succ []) x xs lit'
      let htot ← Lean.Meta.mkEqTrans (← Lean.Meta.mkEqTrans h0 h1) hr
      return ⟨r, htot⟩
  | none =>
    let l : Q(Nat) ← Lean.Meta.whnf q(($cur)[$lit]?.getD default)
    have : $l =Q ($cur)[$lit]?.getD default := .unsafeIntro
    return ⟨l, q(rfl)⟩

def evalNatListGetDM (lvls : Q(List Nat)) (i : Q(Nat)) :
    TypecheckerM ((r : Q(Nat)) × Q(($lvls)[$i]?.getD default = $r)) := do
  let idx? ←
    if let some n := i.rawNatLit? then pure (some n)
    else (Lean.Meta.evalNat (← Lean.Meta.whnf i)).run
  let some idx := idx? | do
    let l : Q(Nat) ← Lean.Meta.whnf q(($lvls)[$i]?.getD default)
    have : $l =Q ($lvls)[$i]?.getD default := .unsafeIntro
    return ⟨l, q(rfl)⟩
  let lit : Q(Nat) := Lean.mkNatLit idx
  have : $i =Q $lit := .unsafeIntro
  evalNatListGetDGoM lvls idx lit true

def evalNatListGetD (lvls : Q(List Nat)) (i : Q(Nat)) :
    Lean.MetaM ((r : Q(Nat)) × Q(($lvls)[$i]?.getD default = $r)) :=
  TypecheckerM.run (evalNatListGetDM lvls i)

/-- Synthesize the universe level of an expression given the context levels,
returning a kernel-checkable equality `synthLvl.go lvls e = l` while preserving
symbolic `Nat` expressions. -/
private partial def evalSynthLvlM (lvls : Q(List Nat)) (e : Q(Expr $χ)) :
    TypecheckerM ((l : Q(Nat)) × Q(synthLvl.go $lvls $e = $l)) := do
  let key := (⟨lvls⟩, ⟨e⟩)
  if let some (l, pf) := (← get).evalSynthLvl[key]? then return ⟨l, pf⟩
  eventually (fun ⟨l, pf⟩ =>
    modify fun st => { st with evalSynthLvl := st.evalSynthLvl.insert key (l, pf) }) do
  match e with
  | ~q(.ax _ $A) => evalSynthLvlM lvls A
  | ~q(.bvar $i) =>
    let ⟨r, hr⟩ ← evalNatListGetDM lvls i
    return ⟨r, hr⟩
  | ~q(.pi $A $B) | ~q(.sigma $A $B) =>
    let ⟨k, hk⟩ ← evalSynthLvlM lvls A
    let ⟨k', hk'⟩ ← evalSynthLvlM q($k :: $lvls) B
    let ⟨l, hl⟩ ← simplifyNatM q(max $k $k')
    return ⟨l, q((congr (congrArg max $hk)
      ((congrArg (fun x => synthLvl.go (x :: $lvls) $B) $hk).trans $hk')).trans $hl)⟩
  | ~q(.Id $A _ _) => evalSynthLvlM lvls A
  | ~q(.lam $A $b) =>
    let ⟨k, hk⟩ ← evalSynthLvlM lvls A
    let ⟨k', hk'⟩ ← evalSynthLvlM q($k :: $lvls) b
    let ⟨l, hl⟩ ← simplifyNatM q(max $k $k')
    return ⟨l, q((congr (congrArg max $hk)
      ((congrArg (fun x => synthLvl.go (x :: $lvls) $b) $hk).trans $hk')).trans $hl)⟩
  | ~q(.app $B _ $a) =>
    let ⟨k, hk⟩ ← evalSynthLvlM lvls a
    let ⟨l, hl⟩ ← evalSynthLvlM q($k :: $lvls) B
    return ⟨l, q((congrArg (fun x => synthLvl.go (x :: $lvls) $B) $hk).trans $hl)⟩
  | ~q(.pair _ $t $u) =>
    let ⟨k, hk⟩ ← evalSynthLvlM lvls t
    let ⟨k', hk'⟩ ← evalSynthLvlM lvls u
    let ⟨l, hl⟩ ← simplifyNatM q(max $k $k')
    return ⟨l, q((congr (congrArg max $hk) $hk').trans $hl)⟩
  | ~q(.fst $A _ _) => evalSynthLvlM lvls A
  | ~q(.snd $A $B _) =>
    let ⟨k, hk⟩ ← evalSynthLvlM lvls A
    let ⟨l, hl⟩ ← evalSynthLvlM q($k :: $lvls) B
    return ⟨l, q((congrArg (fun x => synthLvl.go (x :: $lvls) $B) $hk).trans $hl)⟩
  | ~q(.refl $t) => evalSynthLvlM lvls t
  | ~q(.idRec _ _ $r _ _) => evalSynthLvlM lvls r
  | ~q(.univ $n) => simplifyNatM q($n + 1)
  | ~q(.el $a) =>
    let ⟨k, hk⟩ ← evalSynthLvlM lvls a
    let ⟨l, hl⟩ ← simplifyNatM q($k - 1)
    return ⟨l, q((congrArg (· - 1) $hk).trans $hl)⟩
  | ~q(.code $A) =>
    let ⟨k, hk⟩ ← evalSynthLvlM lvls A
    let ⟨l, hl⟩ ← simplifyNatM q($k + 1)
    return ⟨l, q((congrArg (· + 1) $hk).trans $hl)⟩
  | _ =>
    let ⟨l, hl⟩ ← simplifyNatM q(synthLvl.go $lvls $e)
    return ⟨l, hl⟩

private theorem inv_fst_full {χ : Type _} {E : Axioms χ} {Γ : Ctx χ} {A B C p : Expr χ} {l : ℕ} :
    E ∣ Γ ⊢[l] .fst A B p : C →
    ∃ l', WfTp E ((A, l) :: Γ) l' B ∧ WfTm E Γ (max l l') (.sigma A B) p ∧ EqTp E Γ l C A := by
  mutual_induction WfTm
  case fst' =>
    intros; rename_i eq; cases eq
    exact ⟨_, ‹_›, ‹_›, .refl_tp (WfTp.wf_binder ‹_›)⟩
  case conv => grind [EqTp.symm_tp, EqTp.trans_tp]

private theorem inv_snd_full {χ : Type _} {E : Axioms χ} {Γ : Ctx χ} {A B C p : Expr χ} {l' : ℕ} :
    E ∣ Γ ⊢[l'] .snd A B p : C →
    ∃ l, WfTp E ((A, l) :: Γ) l' B ∧ WfTm E Γ (max l l') (.sigma A B) p ∧
      EqTp E Γ l' C (B.subst (Expr.fst A B p).toSb) := by
  mutual_induction WfTm
  case snd' =>
    intros; rename_i eq; cases eq
    exact ⟨_, ‹_›, ‹_›, .refl_tp (WfTp.subst ‹_› (WfSb.toSb (WfTm.fst ‹_› ‹_›)))⟩
  case conv => grind [EqTp.symm_tp, EqTp.trans_tp]

mutual

/-- Evaluate a type in an environment of values.

Note: we use `as_aux_lemma` pervasively to minimize the size of produced proof terms. -/
partial def evalTp (env : Q(List (Val $χ))) (lvls : Q(List Nat)) (T' : Q(Expr $χ)) :
    TypecheckerM ((v : Q(Val $χ)) ×
      Q(∀ {E Γ Δ σ l}, EnvEqSb E Δ $env σ Γ → $lvls = Γ.map (·.2) →
        (E ∣ Γ ⊢[l] ($T')) → ValEqTp E Δ l $v (($T').subst σ))) := do
  let key := (⟨env⟩, ⟨lvls⟩, ⟨T'⟩)
  if let some (v, pf) := (← get).evalTp[key]? then return ⟨v, pf⟩
  eventually (fun ⟨v, pf⟩ =>
    modify fun st => { st with evalTp := st.evalTp.insert key (v, pf) }) do
  /- TODO: establish a convention for when inputs are supposed to be in WHNF.
  Should `evalTp` reject types not in WHNF?
  Then we'd need to evaluate them in `lookup`,
  and other places where compound quotations are produced.
  On the other hand, lazy evaluation may be more efficient. -/
  let T : Q(Expr $χ) ← if isExprTpCtor T' then pure T' else Lean.Meta.whnf T'
  have _ : $T =Q $T' := .unsafeIntro
  match T with
  | ~q(.pi $A $B) => do
    let ⟨l, hl⟩ ← evalSynthLvlM q($lvls) q($A)
    let ⟨l', hl'⟩ ← evalSynthLvlM q($l :: $lvls) q($B)
    let ⟨vA, vApost⟩ ← evalTp q($env) q($lvls) q($A)
    return ⟨q(.pi $l $l' $vA (.of_expr $env $lvls $B)), q(by as_aux_lemma =>
      introv env hlvls T
      obtain ⟨l₁, l₂, rfl, B⟩ := T.inv_pi
      have h1 : l₁ = $l := B.wf_binder.lvl_eq_synthLvl.trans <|
        (congrArg (fun xs => synthLvl.go xs $A) hlvls.symm).trans $hl
      have h2 : l₂ = $l' := B.lvl_eq_synthLvl.trans <|
        (congrArg (fun xs => synthLvl.go xs $B) (congrArg₂ List.cons h1 hlvls.symm)).trans $hl'
      subst h1 h2
      have vAeq := $vApost env hlvls B.wf_binder
      apply ValEqTp.pi vAeq
      apply ClosEqTp.clos_tp env hlvls (EqTp.refl_tp vAeq.wf_tp) B
    )⟩
  | ~q(.sigma $A $B) => do
    let ⟨l, hl⟩ ← evalSynthLvlM q($lvls) q($A)
    let ⟨l', hl'⟩ ← evalSynthLvlM q($l :: $lvls) q($B)
    let ⟨vA, vApost⟩ ← evalTp q($env) q($lvls) q($A)
    return ⟨q(.sigma $l $l' $vA (.of_expr $env $lvls $B)), q(by as_aux_lemma =>
      introv env hlvls T
      obtain ⟨l₁, l₂, rfl, B⟩ := T.inv_sigma
      have h1 : l₁ = $l := B.wf_binder.lvl_eq_synthLvl.trans <|
        (congrArg (fun xs => synthLvl.go xs $A) hlvls.symm).trans $hl
      have h2 : l₂ = $l' := B.lvl_eq_synthLvl.trans <|
        (congrArg (fun xs => synthLvl.go xs $B) (congrArg₂ List.cons h1 hlvls.symm)).trans $hl'
      subst h1 h2
      have vAeq := $vApost env hlvls B.wf_binder
      apply ValEqTp.sigma vAeq
      apply ClosEqTp.clos_tp env hlvls (EqTp.refl_tp vAeq.wf_tp) B
    )⟩
  | ~q(.Id $A $t $u) => do
    let ⟨l, hl⟩ ← evalSynthLvlM q($lvls) q($A)
    let ⟨vA, vApost⟩ ← evalTp q($env) q($lvls) q($A)
    let ⟨vt, vtpost⟩ ← evalTm q($env) q($lvls) q($t)
    let ⟨vu, vupost⟩ ← evalTm q($env) q($lvls) q($u)
    return ⟨q(.Id $l $vA $vt $vu), q(by as_aux_lemma =>
      introv env hlvls T
      simp +zetaDelta only [Expr.subst]
      have ⟨t, u⟩ := T.inv_Id
      have h1 : l = $l := t.wf_tp.lvl_eq_synthLvl.trans <|
        (congrArg (fun xs => synthLvl.go xs $A) hlvls.symm).trans $hl
      subst h1
      apply ValEqTp.Id ($vApost env hlvls t.wf_tp) ($vtpost env hlvls t) ($vupost env hlvls u)
    )⟩
  | ~q(.el $a) => do
    let ⟨va, vapost⟩ ← evalTm q($env) q($lvls) q($a)
    let ⟨v, vpost⟩ ← evalEl q($va)
    return ⟨v, q(by as_aux_lemma =>
      introv env hlvls T
      have := $vapost env hlvls T.inv_el
      exact $vpost this
    )⟩
  | ~q(.univ $l) =>
    return ⟨q(.univ $l), q(by as_aux_lemma =>
      introv env hlvls T
      cases T.inv_univ
      have := T.le_univMax
      exact ValEqTp.univ env.wf_dom (by omega)
    )⟩
  | T => throwError "expected a type, got{Lean.indentExpr T}"

/-- Evaluate a term in an environment of values. -/
partial def evalTm (env : Q(List (Val $χ))) (lvls : Q(List Nat)) (t' : Q(Expr $χ)) :
    TypecheckerM ((v : Q(Val $χ)) ×
      Q(∀ {E Γ Δ σ A l}, EnvEqSb E Δ $env σ Γ → $lvls = Γ.map (·.2) →
        (E ∣ Γ ⊢[l] ($t') : A) → ValEqTm E Δ l $v (($t').subst σ) (A.subst σ))) := do
  let key := (⟨env⟩, ⟨lvls⟩, ⟨t'⟩)
  if let some (v, pf) := (← get).evalTm[key]? then return ⟨v, pf⟩
  eventually (fun ⟨v, pf⟩ =>
    modify fun st => { st with evalTm := st.evalTm.insert key (v, pf) }) do
  -- TODO: see comment at `evalTp`.
  let t : Q(Expr $χ) ← if isExprTmCtor t' then pure t' else Lean.Meta.whnf t'
  have _ : $t =Q $t' := .unsafeIntro
  match t with
  | ~q(.ax $c $A) =>
    let ⟨vA, vApost⟩ ← evalTp q($env) q($lvls) q($A)
    return ⟨q(.neut (.ax $c $vA) $vA), q(by as_aux_lemma =>
      introv env hlvls t
      have ⟨Al, Ec, hAeq, _, eq⟩ := t.inv_ax
      have := $vApost env hlvls (hAeq ▸ eq.wf_right)
      subst_vars
      apply ValEqTm.conv_tp _ (eq.subst env.wf_sb).symm_tp
      apply ValEqTm.neut_tm this
      simp +zetaDelta only [Expr.subst, Expr.subst_of_isClosed _ Al.2] at this ⊢
      apply NeutEqTm.ax env.wf_dom Ec this
    )⟩
  | ~q(.bvar $i) => do
    /- We evaluate the list access and error if a concrete element doesn't pop out.
    We do this (instead of producing e.g. `q($env[$i]? |>.getD default)`) to catch errors here,
    rather than when the value is weak-head normalized and inspected at a later point. -/
    let idx? ←
      if let some n := i.rawNatLit? then pure (some n)
      else (Lean.Meta.evalNat (← Lean.Meta.whnf i)).run
    let v' ← match idx?.bind (evalValListGet? env) with
      | some v' => pure v'
      | none =>
        let v : Q(Option (Val $χ)) ← Lean.Meta.whnf q($env[$i]?)
        let ~q(some $v') := v
          | throwError "bvar {i} may be out of range\
            in evaluation environment{Lean.indentExpr env}\n\
            note: expected 'some _', got{Lean.indentExpr v}"
        pure v'
    let vOpt : Q(Option (Val $χ)) := q(some $v')
    have : $vOpt =Q $env[$i]? := .unsafeIntro -- FIXME: `whnfQ`?
    let hlookup : Q($env[$i]? = $vOpt) ← Lean.Meta.mkEqRefl vOpt
    return ⟨v', q(by as_aux_lemma =>
      introv env hlvls t
      have ⟨_, lk, eq⟩ := t.inv_bvar
      apply ValEqTm.conv_tp _ (eq.subst env.wf_sb).symm_tp
      convert env.lookup_eq lk using 1
      have ⟨_, h⟩ := List.getElem?_eq_some_iff.mp $hlookup
      rw [h]
      all_goals rfl
    )⟩
  | ~q(.lam $C $b) => do
    let ⟨k, hk⟩ ← evalSynthLvlM q($lvls) q($C)
    let ⟨k', hk'⟩ ← evalSynthLvlM q($k :: $lvls) q($b)
    let ⟨vC, vCpost⟩ ← evalTp q($env) q($lvls) q($C)
    return ⟨q(.lam $k $k' $vC (.of_expr $env $lvls $b)), q(by as_aux_lemma =>
      introv env hlvls t
      obtain ⟨l₁, l₂, B, rfl, b, eq⟩ := t.inv_lam
      have h1 : l₁ = $k := b.wf_binder.lvl_eq_synthLvl.trans <|
        (congrArg (fun xs => synthLvl.go xs $C) hlvls.symm).trans $hk
      have h2 : l₂ = $k' := b.lvl_eq_synthLvl.trans <|
        (congrArg (fun xs => synthLvl.go xs $b) (congrArg₂ List.cons h1 hlvls.symm)).trans $hk'
      subst h1 h2
      have C := b.wf_binder
      apply ValEqTm.conv_tp _ (eq.subst env.wf_sb).symm_tp
      apply ValEqTm.lam ($vCpost env hlvls C) <| ClosEqTm.clos_tm env hlvls _ _ b
      . exact EqTp.refl_tp <| C.subst env.wf_sb
      . exact EqTp.refl_tp <| b.wf_tp.subst (env.wf_sb.up C)
    )⟩
  | ~q(.app $B $f $a) => do
    let ⟨vf, vfpost⟩ ← evalTm q($env) q($lvls) q($f)
    let ⟨va, vapost⟩ ← evalTm q($env) q($lvls) q($a)
    let ⟨v, vpost⟩ ← evalApp q($vf) q($va)
    return ⟨v, q(by as_aux_lemma =>
      introv env hlvls t
      obtain ⟨l₁, A, f, a, eq⟩ := t.inv_app
      have ⟨l₁', l₂', hmax, hB⟩ := f.wf_tp.inv_pi
      have hl₁ : l₁' = l₁ := hB.wf_binder.uniq_lvl a.wf_tp
      subst hl₁
      have hl₂ : l₂' = l := (hB.subst (WfSb.toSb a)).uniq_lvl eq.wf_right
      subst hl₂
      apply $vpost (hB.subst (env.wf_sb.up hB.wf_binder))
        ($vfpost env hlvls f) ($vapost env hlvls a) |>.conv_tp
      convert eq.subst env.wf_sb |>.symm_tp using 1
      autosubst
    )⟩
  | ~q(.pair $B $f $s) => do
    let ⟨k, hk⟩ ← evalSynthLvlM q($lvls) q($f)
    let ⟨k', hk'⟩ ← evalSynthLvlM q($lvls) q($s)
    let ⟨vf, vfpost⟩ ← evalTm q($env) q($lvls) q($f)
    let ⟨vs, vspost⟩ ← evalTm q($env) q($lvls) q($s)
    return ⟨q(.pair $k $k' $vf $vs), q(by as_aux_lemma =>
      introv env hlvls t
      obtain ⟨l₁, l₂, _, rfl, f, s, eq⟩ := t.inv_pair
      have h1 : l₁ = $k := f.lvl_eq_synthLvl.trans <|
        (congrArg (fun xs => synthLvl.go xs $f) hlvls.symm).trans $hk
      have h2 : l₂ = $k' := s.lvl_eq_synthLvl.trans <|
        (congrArg (fun xs => synthLvl.go xs $s) hlvls.symm).trans $hk'
      subst h1 h2
      have ⟨l₁', l₂', hmax, B⟩ := eq.wf_right.inv_sigma
      have hl₁ : l₁' = l₁ := B.wf_binder.uniq_lvl f.wf_tp
      subst hl₁
      have hl₂ : l₂' = l₂ := (B.subst (WfSb.toSb f)).uniq_lvl s.wf_tp
      subst hl₂
      apply ValEqTm.conv_tp _ (eq.subst env.wf_sb).symm_tp
      apply ValEqTm.pair (B.subst (env.wf_sb.up B.wf_binder)) ($vfpost env hlvls f)
      convert ($vspost env hlvls s) using 1
      autosubst
    )⟩
  | ~q(.fst $A $B $p) => do
    let ⟨vp, vppost⟩ ← evalTm q($env) q($lvls) q($p)
    let ⟨v, vpost⟩ ← evalFst q($vp)
    return ⟨v, q(by as_aux_lemma =>
      introv env hlvls t
      obtain ⟨l₂, hB, p, eq⟩ := inv_fst_full t
      apply ValEqTm.conv_tp _ (eq.subst env.wf_sb).symm_tp
      have hp' := $vppost env hlvls p
      exact $vpost (hB.subst (env.wf_sb.up hB.wf_binder)) hp'
    )⟩
  | ~q(.snd $A $B $p) => do
    let ⟨vp, vppost⟩ ← evalTm q($env) q($lvls) q($p)
    let ⟨v, vpost⟩ ← evalSnd q($vp)
    return ⟨v, q(by as_aux_lemma =>
      introv env hlvls t
      obtain ⟨l₁, hB, p, eq⟩ := inv_snd_full t
      apply ValEqTm.conv_tp _ (eq.subst env.wf_sb).symm_tp
      have hp' := $vppost env hlvls p
      have := $vpost (hB.subst (env.wf_sb.up hB.wf_binder)) hp'
      convert this using 1
      all_goals first | rfl | autosubst
    )⟩
  | ~q(.refl $u) => do
    let ⟨l, hl⟩ ← evalSynthLvlM q($lvls) q($u)
    let ⟨vu, vupost⟩ ← evalTm q($env) q($lvls) q($u)
    return ⟨q(.refl $l $vu), q(by as_aux_lemma =>
      introv env hlvls t
      have ⟨_, u, eq⟩ := t.inv_refl
      have h1 : l = $l := u.lvl_eq_synthLvl.trans <|
        (congrArg (fun xs => synthLvl.go xs $u) hlvls.symm).trans $hl
      subst h1
      apply ValEqTm.conv_tp _ (eq.subst env.wf_sb).symm_tp
      apply ValEqTm.refl ($vupost env hlvls u)
    )⟩
  | ~q(.idRec $t $M $r $u $h) => do
    let ⟨l', hl'⟩ ← evalSynthLvlM q($lvls) q($r)
    let ⟨vr, vrpost⟩ ← evalTm q($env) q($lvls) q($r)
    let ⟨vh, vhpost⟩ ← evalTm q($env) q($lvls) q($h)
    let ⟨v, vpost⟩ ← evalIdRec q($l') q(.of_expr $env $lvls $M) q($vr) q($vh)
    return ⟨v, q(by as_aux_lemma =>
      introv env hlvls rec
      have ⟨l₁, _, t, M, r, u, h, eq⟩ := rec.inv_idRec
      have h1 : l = $l' := r.lvl_eq_synthLvl.trans <|
        (congrArg (fun xs => synthLvl.go xs $r) hlvls.symm).trans $hl'
      subst h1
      apply ValEqTm.conv_tp _ (eq.subst env.wf_sb).symm_tp
      rw [Expr.subst_snoc_toSb_subst]
      have tE := t.subst env.wf_sb
      apply $vpost _ (autosubst% $vrpost env hlvls r) ($vhpost env hlvls h)
      apply Clos₂EqTp.clos₂_tp env hlvls (.refl_tp tE.wf_tp) _ M
      autosubst; apply EqTp.refl_tp <| autosubst% WfTp.Id_bvar tE
    )⟩
  | ~q(.code $A) => do
    let ⟨vA, vApost⟩ ← evalTp q($env) q($lvls) q($A)
    return ⟨q(.code $vA), q(by as_aux_lemma =>
      introv env hlvls t
      obtain ⟨_, rfl, A, eq⟩ := t.inv_code
      apply ValEqTm.conv_tp _ (eq.subst env.wf_sb).symm_tp
      have := t.le_univMax
      apply ValEqTm.code (by omega) ($vApost env hlvls A)
    )⟩
  | t => throwError "expected a term, got{Lean.indentExpr t}"

/-- Evaluate a type value in a new environment.

This operation is not commonly implemented in NbE variants.
We need it as an alternative to readback:
when having to produce a type closure from a type value,
instead of reading back and storing `Clos.of_expr`,
we store `Clos.of_val`.
However, that means we may later need to evaluate the stored value in a new environment,
and `evalValTp` does that. -/
partial def evalValTp (env : Q(List (Val $χ))) (vT' : Q(Val $χ)) :
    TypecheckerM ((v : Q(Val $χ)) ×
      Q(∀ {E Γ Δ A σ l}, EnvEqSb E Δ $env σ Γ → ValEqTp E Γ l $vT' A →
        ValEqTp E Δ l $v (A.subst σ))) := do
  let key := (⟨env⟩, ⟨vT'⟩)
  if let some (v, pf) := (← get).evalValTp[key]? then return ⟨v, pf⟩
  eventually (fun ⟨v, pf⟩ =>
    modify fun st => { st with evalValTp := st.evalValTp.insert key (v, pf) }) do
  let vT : Q(Val $χ) ← if isValTpCtor vT' then pure vT' else Lean.Meta.whnf vT'
  have _ : $vT =Q $vT' := .unsafeIntro
  match vT with
  | ~q(.pi $k $k' $vA $vB) =>
    let ⟨vB, vBpost⟩ ← forceClosTp q(($env).length) q($k) q($vA) q($vB)
    let ⟨vA, vApost⟩ ← evalValTp q($env) q($vA)
    return ⟨q(.pi $k $k' $vA (.of_val $env $vB)), q(by as_aux_lemma =>
      introv env vT
      have ⟨_, _, _, vA, vB, eq⟩ := vT.inv_pi
      subst_vars
      apply ValEqTp.conv_tp _ (eq.subst env.wf_sb).symm_tp
      have vAσ := $vApost env vA
      apply ValEqTp.pi vAσ
      apply ClosEqTp.clos_val_tp env (EqTp.refl_tp vAσ.wf_tp) <|
        $vBpost env.eq_length vA vB
    )⟩
  | ~q(.sigma $k $k' $vA $vB) =>
    let ⟨vB, vBpost⟩ ← forceClosTp q(($env).length) q($k) q($vA) q($vB)
    let ⟨vA, vApost⟩ ← evalValTp q($env) q($vA)
    return ⟨q(.sigma $k $k' $vA (.of_val $env $vB)), q(by as_aux_lemma =>
      introv env vT
      have ⟨_, _, _, vA, vB, eq⟩ := vT.inv_sigma
      subst_vars
      apply ValEqTp.conv_tp _ (eq.subst env.wf_sb).symm_tp
      have vAσ := $vApost env vA
      apply ValEqTp.sigma vAσ
      apply ClosEqTp.clos_val_tp env (EqTp.refl_tp vAσ.wf_tp) <|
        $vBpost env.eq_length vA vB
    )⟩
  | ~q(.Id $k $vA $vt $vu) =>
    let ⟨vA, vApost⟩ ← evalValTp q($env) q($vA)
    let ⟨vt, vtpost⟩ ← evalValTm q($env) q($vt)
    let ⟨vu, vupost⟩ ← evalValTm q($env) q($vu)
    return ⟨q(.Id $k $vA $vt $vu), q(by as_aux_lemma =>
      introv env vT
      have ⟨_, _, _, _, vA, vt, vu, eq⟩ := vT.inv_Id
      subst_vars
      apply ValEqTp.conv_tp _ (eq.subst env.wf_sb).symm_tp
      apply ValEqTp.Id ($vApost env vA) ($vtpost env vt) ($vupost env vu)
    )⟩
  | ~q(.univ $l) => return ⟨q(.univ $l), q(by as_aux_lemma =>
      introv env vT
      have ⟨_, eq⟩ := vT.inv_univ
      have := eq.le_univMax
      subst_vars
      apply ValEqTp.conv_tp _ (eq.subst env.wf_sb).symm_tp
      apply ValEqTp.univ env.wf_dom (by omega)
    )⟩
  | ~q(.el $na) =>
    let ⟨va, vapost⟩ ← evalNeutTm q($env) q($na)
    let ⟨v, vpost⟩ ← evalEl q($va)
    return ⟨v, q(by as_aux_lemma =>
      introv env vT
      have ⟨_, na, eq⟩ := vT.inv_el
      apply ValEqTp.conv_tp _ (eq.subst env.wf_sb).symm_tp
      exact $vpost ($vapost env na)
    )⟩
  | vT => throwError "expected a normal type, got{Lean.indentExpr vT}"

/-- Evaluate a term value in a new environment. -/
partial def evalValTm (env : Q(List (Val $χ))) (vt : Q(Val $χ)) :
    TypecheckerM ((v : Q(Val $χ)) ×
      Q(∀ {E Γ Δ A t σ l}, EnvEqSb E Δ $env σ Γ → ValEqTm E Γ l $vt t A →
        ValEqTm E Δ l $v (t.subst σ) (A.subst σ))) := do
  let key := (⟨env⟩, ⟨vt⟩)
  if let some (v, pf) := (← get).evalValTm[key]? then return ⟨v, pf⟩
  eventually (fun ⟨v, pf⟩ =>
    modify fun st => { st with evalValTm := st.evalValTm.insert key (v, pf) }) do
  match vt with
  | ~q(.lam $k $k' $vA $b) =>
    -- NOTE: the binder type argument to `forceClosTm` is the only reason we annotate `Val.lam`.
    let ⟨vb, vbpost⟩ ← forceClosTm q(($env).length) q($k) q($vA) q($b)
    let ⟨vA, vApost⟩ ← evalValTp q($env) q($vA)
    return ⟨q(.lam $k $k' $vA (.of_val $env $vb)), q(by as_aux_lemma =>
      introv env vt
      have ⟨_, _, _, _, vA, vb, eqt, eq⟩ := vt.inv_lam
      subst_vars
      apply ValEqTm.conv_tm _ (eqt.subst env.wf_sb).symm_tm
      apply ValEqTm.conv_tp _ (eq.subst env.wf_sb).symm_tp
      have vAσ := $vApost env vA
      apply ValEqTm.lam vAσ
      apply ClosEqTm.clos_val_tm env (EqTp.refl_tp vAσ.wf_tp)
        (EqTp.refl_tp <| vb.wf_tm.wf_tp.subst (env.wf_sb.up vA.wf_tp))
        ($vbpost env.eq_length vA vb)
    )⟩
  | ~q(.pair $k $k' $vf $vs) =>
    let ⟨vf, vfpost⟩ ← evalValTm q($env) q($vf)
    let ⟨vs, vspost⟩ ← evalValTm q($env) q($vs)
    return ⟨q(.pair $k $k' $vf $vs), q(by as_aux_lemma =>
      introv env vt
      have ⟨_, _, _, _, _, vf, vs, eqt, eq⟩ := vt.inv_pair
      subst_vars
      apply ValEqTm.conv_tm _ (eqt.subst env.wf_sb).symm_tm
      apply ValEqTm.conv_tp _ (eq.subst env.wf_sb).symm_tp
      have ⟨l₁, l₂, _, B⟩ := eq.wf_right.inv_sigma
      have hl₁ : l₁ = $k := B.wf_binder.uniq_lvl vf.wf_tm.wf_tp
      subst hl₁
      have hl₂ : l₂ = $k' := (B.subst (WfSb.toSb vf.wf_tm)).uniq_lvl vs.wf_tm.wf_tp
      subst hl₂
      apply ValEqTm.pair (B.subst (env.wf_sb.up B.wf_binder)) ($vfpost env vf)
      convert ($vspost env vs) using 1; autosubst
    )⟩
  | ~q(.refl $k $va) =>
    let ⟨va, vapost⟩ ← evalValTm q($env) q($va)
    return ⟨q(.refl $k $va), q(by as_aux_lemma =>
      introv env vt
      have ⟨_, _, _, va, eqt, eq⟩ := vt.inv_refl
      subst_vars
      apply ValEqTm.conv_tm _ (eqt.subst env.wf_sb).symm_tm
      apply ValEqTm.conv_tp _ (eq.subst env.wf_sb).symm_tp
      apply ValEqTm.refl ($vapost env va)
    )⟩
  | ~q(.code $vA) =>
    let ⟨vA, vApost⟩ ← evalValTp q($env) q($vA)
    return ⟨q(.code $vA), q(by as_aux_lemma =>
      introv env vt
      have ⟨_, _, _, vA, eqt, eq⟩ := vt.inv_code
      subst_vars
      apply ValEqTm.conv_tm _ (eqt.subst env.wf_sb).symm_tm
      apply ValEqTm.conv_tp _ (eq.subst env.wf_sb).symm_tp
      have := eq.le_univMax
      apply ValEqTm.code (by omega) ($vApost env vA)
    )⟩
  | ~q(.neut $n _) =>
    let ⟨v, vpost⟩ ← evalNeutTm q($env) q($n)
    return ⟨v, q(by as_aux_lemma =>
      introv env vt
      have ⟨_, n⟩ := vt.inv_neut
      exact $vpost env n
    )⟩
  | vt => throwError "expected a normal term, got{Lean.indentExpr vt}"

/-- Evaluate a neutral term in a new environment. -/
partial def evalNeutTm (env : Q(List (Val $χ))) (nt : Q(Neut $χ)) :
    TypecheckerM ((v : Q(Val $χ)) ×
      Q(∀ {E Γ Δ A t σ l}, EnvEqSb E Δ $env σ Γ → NeutEqTm E Γ l $nt t A →
        ValEqTm E Δ l $v (t.subst σ) (A.subst σ))) := do
  let key := (⟨env⟩, ⟨nt⟩)
  if let some (v, pf) := (← get).evalNeutTm[key]? then return ⟨v, pf⟩
  eventually (fun ⟨v, pf⟩ =>
    modify fun st => { st with evalNeutTm := st.evalNeutTm.insert key (v, pf) }) do
  match nt with
  | ~q(.ax $c $vA) =>
    -- FIXME: should be possible to skip reevaluating `vA` as it's closed,
    -- so should be WF in any context.
    let ⟨vA, vApost⟩ ← evalValTp q($env) q($vA)
    return ⟨q(.neut (.ax $c $vA) $vA), q(by as_aux_lemma =>
      introv env nt
      have ⟨Al, _, Ec, vA, eqt, eq⟩ := nt.inv_ax
      subst_vars
      apply ValEqTm.conv_tm _ (eqt.subst env.wf_sb).symm_tm
      apply ValEqTm.conv_tp _ (eq.subst env.wf_sb).symm_tp
      simp only [Expr.subst, Expr.subst_of_isClosed _ Al.2]
      refine have h := ?_; ValEqTm.neut_tm h (.ax env.wf_dom Ec h)
      simpa [Expr.subst_of_isClosed _ Al.2] using $vApost env vA
    )⟩
  | ~q(.bvar $i) =>
    let idx? ←
      if let some n := i.rawNatLit? then pure (some n)
      else (Lean.Meta.evalNat (← Lean.Meta.whnf i)).run
    let fast? := do
      let idx ← idx?
      let len ← evalValListLen? env
      if idx < len then evalValListGet? env (len - idx - 1) else none
    let v' ← match fast? with
      | some v' => pure v'
      | none =>
        let v : Q(Option (Val $χ)) ← Lean.Meta.whnf q($env[($env).length - $i - 1]?)
        let ~q(some $v') := v
          | throwError "bvar {i} may be out of range in evaluation environment\
            {Lean.indentExpr env}\n\
            note: expected 'some _', got{Lean.indentExpr v}"
        pure v'
    let vOpt : Q(Option (Val $χ)) := q(some $v')
    have : $vOpt =Q $env[($env).length - $i - 1]? := .unsafeIntro
    let hlookup : Q($env[($env).length - $i - 1]? = $vOpt) ← Lean.Meta.mkEqRefl vOpt
    return ⟨v', q(by as_aux_lemma =>
      introv env nt
      have ⟨_, lk, eqt, eq⟩ := nt.inv_bvar
      apply ValEqTm.conv_tm _ (eqt.subst env.wf_sb).symm_tm
      apply ValEqTm.conv_tp _ (eq.subst env.wf_sb).symm_tp
      convert env.lookup_eq lk using 1
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp $hlookup
      congr 3
      exact env.eq_length
      all_goals rfl
    )⟩
  | ~q(.app _ _ _ $nf $va) =>
    let ⟨vf, vfpost⟩ ← evalNeutTm q($env) q($nf)
    let ⟨va, vapost⟩ ← evalValTm q($env) q($va)
    let ⟨v, vpost⟩ ← evalApp q($vf) q($va)
    return ⟨v, q(by as_aux_lemma =>
      introv env nt
      have ⟨_, _, _, _, _, B, _, nf, va, eqt, eq⟩ := nt.inv_app
      subst_vars
      apply ValEqTm.conv_tm _ (eqt.subst env.wf_sb).symm_tm
      apply ValEqTm.conv_tp _ (eq.subst env.wf_sb).symm_tp
      convert ($vpost (B.subst (env.wf_sb.up B.wf_binder))
        ($vfpost env nf) ($vapost env va)) using 1
      all_goals autosubst
    )⟩
  | ~q(.fst $k $k' $np) =>
    let ⟨vp, vppost⟩ ← evalNeutTm q($env) q($np)
    let ⟨v, vpost⟩ ← evalFst q($vp)
    return ⟨v, q(by as_aux_lemma =>
      introv env nt
      have ⟨_, _, _, _, B, np_eq, eqt, eq⟩ := nt.inv_fst
      subst_vars
      apply ValEqTm.conv_tm _ (eqt.subst env.wf_sb).symm_tm
      apply ValEqTm.conv_tp _ (eq.subst env.wf_sb).symm_tp
      exact $vpost (B.subst (env.wf_sb.up B.wf_binder)) ($vppost env np_eq)
    )⟩
  | ~q(.snd $k $k' $np) =>
    let ⟨vp, vppost⟩ ← evalNeutTm q($env) q($np)
    let ⟨v, vpost⟩ ← evalSnd q($vp)
    return ⟨v, q(by as_aux_lemma =>
      introv env nt
      have ⟨_, _, _, _, B, np_eq, eqt, eq⟩ := nt.inv_snd
      subst_vars
      apply ValEqTm.conv_tm _ (eqt.subst env.wf_sb).symm_tm
      apply ValEqTm.conv_tp _ (eq.subst env.wf_sb).symm_tp
      convert ($vpost (B.subst (env.wf_sb.up B.wf_binder)) ($vppost env np_eq)) using 1
      all_goals autosubst
    )⟩
  | ~q(.idRec $k $k' $vA $va $cM $vr $vh) =>
    /- NOTE: the type arguments to `forceClos₂Tp`
    are the only reason we annotate `Neut.idRec` with `vA`, `va`. -/
    let ⟨cM, cMpost⟩ ← forceClos₂Tp q(($env).length) q($k) q($k)
      q($vA) q(.Id $k $vA $va (.neut (.bvar ($env).length) $vA)) q($cM)
    let ⟨vr, vrpost⟩ ← evalValTm q($env) q($vr)
    let ⟨vh, vhpost⟩ ← evalNeutTm q($env) q($vh)
    let ⟨v, vpost⟩ ← evalIdRec q($k') q(.of_val $env $cM) q($vr) q($vh)
    return ⟨v, q(by as_aux_lemma =>
      introv env nt
      have ⟨_, _, _, _, _, _, _, vA, va, cM, vr, vh, eqt, eq⟩ := nt.inv_idRec
      subst_vars
      apply ValEqTm.conv_tm _ (eqt.subst env.wf_sb).symm_tm
      apply ValEqTm.conv_tp _ (eq.subst env.wf_sb).symm_tp
      rw [Expr.subst_snoc_toSb_subst]
      apply $vpost _ (autosubst% $vrpost env vr) ($vhpost env vh)
      have w := vA.wf_tp
      refine have vId := ?_;
        Clos₂EqTp.clos₂_val_tp
          env
          (.refl_tp <| vA.wf_tp.subst env.wf_sb)
          ?_
          ($cMpost env.eq_length vA vId cM)
      . rw [env.eq_length]; apply ValEqTp.Id_bvar vA va
      . exact autosubst% EqTp.refl_tp <| vId.wf_tp.subst (env.wf_sb.up w)
    )⟩
  | vt => throwError "expected a normal term, got{Lean.indentExpr vt}"

/-- Evaluate a type closure on an argument. -/
partial def evalClosTp (l : Q(Nat)) (vB : Q(Clos $χ)) (vt : Q(Val $χ)) :
    TypecheckerM ((v : Q(Val $χ)) ×
      Q(∀ {E Γ A B t l'}, ClosEqTp E Γ $l l' A $vB B → ValEqTm E Γ $l $vt t A →
        ValEqTp E Γ l' $v (B.subst t.toSb))) := do
  let key := (⟨l⟩, ⟨vB⟩, ⟨vt⟩)
  if let some (v, pf) := (← get).evalClosTp[key]? then return ⟨v, pf⟩
  eventually (fun ⟨v, pf⟩ =>
    modify fun st => { st with evalClosTp := st.evalClosTp.insert key (v, pf) }) do
  match vB with
  | ~q(.of_expr $env $lvls $B) => do
    let ⟨v, vpost⟩ ← evalTp q($vt :: $env) q($l :: $lvls) q($B)
    return ⟨v, q(by as_aux_lemma =>
      introv vB vt
      simp +zetaDelta only at vB
      rcases vB with ⟨env, hlvls, Aeq, B⟩
      convert ($vpost (env.snoc B.wf_binder (vt.conv_tp Aeq.symm_tp))
        (by simp [hlvls]) B) using 1
      autosubst
    )⟩
  | ~q(.of_val $env $vB') => do
    let ⟨v, vpost⟩ ← evalValTp q($vt :: $env) q($vB')
    return ⟨v, q(by as_aux_lemma =>
      introv vB vt
      simp +zetaDelta only at vB
      rcases vB with _ | ⟨env, Aeq, B⟩
      have := env.snoc B.wf_tp.wf_binder (vt.conv_tp Aeq.symm_tp)
      convert ($vpost this B) using 1
      autosubst
    )⟩
  | vB => throwError "expected a type closure, got{Lean.indentExpr vB}"

/-- Evaluate a type closure on a fresh variable. -/
partial def forceClosTp (d : Q(Nat)) (l : Q(Nat)) (vA : Q(Val $χ)) (vB : Q(Clos $χ)) :
    TypecheckerM ((v : Q(Val $χ)) × Q(∀ {E Γ A B l'}, $d = Γ.length →
      ValEqTp E Γ $l $vA A →
      ClosEqTp E Γ $l l' A $vB B →
      ValEqTp E ((A, $l) :: Γ) l' $v B)) := do
  let key := (⟨d⟩, ⟨l⟩, ⟨vA⟩, ⟨vB⟩)
  if let some (v, pf) := (← get).forceClosTp[key]? then return ⟨v, pf⟩
  eventually (fun ⟨v, pf⟩ =>
    modify fun st => { st with forceClosTp := st.forceClosTp.insert key (v, pf) }) do
  let ⟨v, vpost⟩ ← evalClosTp q($l) q($vB) q(.neut (.bvar $d) $vA)
  return ⟨v, q(by as_aux_lemma =>
    introv deq vA vB
    replace vB := vB.wk vA.wf_tp
    replace vA := vA.wk vA.wf_tp
    have := NeutEqTm.bvar vA.wf_tp.wf_ctx (Lookup.zero ..)
    simp only [List.length_cons, ← deq, Nat.sub_zero, Nat.add_one_sub_one] at this
    have := ValEqTm.neut_tm vA this
    convert ($vpost vB this) using 1
    autosubst
  )⟩

/-- Evaluate a type closure on two arguments. -/
partial def evalClos₂Tp (l l' : Q(Nat)) (vC : Q(Clos $χ)) (vt vu : Q(Val $χ)) :
    TypecheckerM ((v : Q(Val $χ)) ×
      Q(∀ {E Γ A B C t u l''}, Clos₂EqTp E Γ A $l B $l' l'' $vC C →
        ValEqTm E Γ $l $vt t A →
        ValEqTm E Γ $l' $vu u (B.subst t.toSb) →
        ValEqTp E Γ l'' $v (C.subst (.snoc t.toSb u)))) := do
  let key := (⟨l⟩, ⟨l'⟩, ⟨vC⟩, ⟨vt⟩, ⟨vu⟩)
  if let some (v, pf) := (← get).evalClos₂Tp[key]? then return ⟨v, pf⟩
  eventually (fun ⟨v, pf⟩ =>
    modify fun st => { st with evalClos₂Tp := st.evalClos₂Tp.insert key (v, pf) }) do
  match vC with
  | ~q(.of_expr $env $lvls $C) => do
    let ⟨v, vpost⟩ ← evalTp q($vu :: $vt :: $env) q($l' :: $l :: $lvls) q($C)
    return ⟨v, q(by as_aux_lemma =>
      introv vC vt vu
      simp +zetaDelta only at vC
      rcases vC with ⟨env, hlvls, Aeq, Beq, C⟩
      have B := C.wf_binder
      have A := B.wf_binder
      have Bteq := Beq.subst <| WfSb.toSb vt.wf_tm
      have := env.snoc A (vt.conv_tp Aeq.symm_tp)
        |>.snoc B (vu.conv_tp <| autosubst% Bteq.symm_tp)
      exact autosubst% $vpost this (by simp [hlvls]) C
    )⟩
  | ~q(.of_val $env $vC') => do
    let ⟨v, vpost⟩ ← evalValTp q($vu :: $vt :: $env) q($vC')
    return ⟨v, q(by as_aux_lemma =>
      introv vC vt vu
      simp +zetaDelta only at vC
      rcases vC with _ | ⟨env, Aeq, Beq, C⟩
      have B := C.wf_tp.wf_binder
      have A := B.wf_binder
      have Bteq := Beq.subst <| WfSb.toSb vt.wf_tm
      have := env.snoc A (vt.conv_tp Aeq.symm_tp)
        |>.snoc B (vu.conv_tp <| autosubst% Bteq.symm_tp)
      exact autosubst% $vpost this C
    )⟩
  | vB => throwError "expected a type closure₂, got{Lean.indentExpr vC}"

partial def forceClos₂Tp (d l l' : Q(Nat)) (vA vB : Q(Val $χ)) (vC : Q(Clos $χ)) :
    TypecheckerM ((v : Q(Val $χ)) × Q(∀ {E Γ A B C l''}, $d = Γ.length →
      ValEqTp E Γ $l $vA A →
      ValEqTp E ((A, $l) :: Γ) $l' $vB B →
      Clos₂EqTp E Γ A $l B $l' l'' $vC C →
      ValEqTp E ((B, $l') :: (A, $l) :: Γ) l'' $v C)) := do
  let key := (⟨d⟩, ⟨l⟩, ⟨l'⟩, ⟨vA⟩, ⟨vB⟩, ⟨vC⟩)
  if let some (v, pf) := (← get).forceClos₂Tp[key]? then return ⟨v, pf⟩
  eventually (fun ⟨v, pf⟩ =>
    modify fun st => { st with forceClos₂Tp := st.forceClos₂Tp.insert key (v, pf) }) do
  let ⟨v, vpost⟩ ← evalClos₂Tp q($l) q($l') q($vC)
    q(.neut (.bvar $d) $vA) q(.neut (.bvar ($d + 1)) $vB)
  return ⟨v, q(by as_aux_lemma =>
    introv deq vA vB vC
    replace vC := vC.wk vA.wf_tp |>.wk vB.wf_tp
    replace vA := vA.wk vA.wf_tp |>.wk vB.wf_tp
    replace vB := vB.wk vB.wf_tp
    have ΓAB := vA.wf_tp.wf_ctx
    have xA := NeutEqTm.bvar ΓAB (Lookup.succ _ <| Lookup.zero ..)
    have xB := NeutEqTm.bvar ΓAB (Lookup.zero ..)
    simp only [List.length_cons, Nat.zero_add, Nat.add_one_sub_one, Nat.sub_zero, ← deq] at xA xB
    exact autosubst% $vpost vC (.neut_tm vA xA) (.neut_tm (autosubst% vB) (autosubst% xB))
  )⟩

/-- Evaluate a term closure on an argument. -/
partial def evalClosTm (l : Q(Nat)) (vb : Q(Clos $χ)) (vt : Q(Val $χ)) :
    TypecheckerM ((v : Q(Val $χ)) ×
      Q(∀ {E Γ A B b t l'}, ClosEqTm E Γ $l l' A B $vb b → ValEqTm E Γ $l $vt t A →
        ValEqTm E Γ l' $v (b.subst t.toSb) (B.subst t.toSb))) := do
  let key := (⟨l⟩, ⟨vb⟩, ⟨vt⟩)
  if let some (v, pf) := (← get).evalClosTm[key]? then return ⟨v, pf⟩
  eventually (fun ⟨v, pf⟩ =>
    modify fun st => { st with evalClosTm := st.evalClosTm.insert key (v, pf) }) do
  match vb with
  | ~q(.of_expr $env $lvls $b) => do
    let ⟨v, vpost⟩ ← evalTm q($vt :: $env) q($l :: $lvls) q($b)
    return ⟨v, q(by as_aux_lemma =>
      introv vb vt
      simp +zetaDelta only at vb
      rcases vb with ⟨env, hlvls, Aeq, Beq, b⟩
      have := env.snoc b.wf_binder (vt.conv_tp Aeq.symm_tp)
      have Beq := Beq.subst <| WfSb.toSb vt.wf_tm
      convert ($vpost this (by simp [hlvls]) b
        |>.conv_tp (by convert Beq using 1; autosubst)) using 1
      autosubst
    )⟩
  | ~q(.of_val $env $vb') => do
    let ⟨v, vpost⟩ ← evalValTm q($vt :: $env) q($vb')
    return ⟨v, q(by as_aux_lemma =>
      introv vb vt
      simp +zetaDelta only at vb
      rcases vb with _ | ⟨env, Aeq, Beq, b⟩
      have := env.snoc b.wf_tm.wf_binder (vt.conv_tp Aeq.symm_tp)
      have Beq := Beq.subst <| WfSb.toSb vt.wf_tm
      convert ($vpost this b |>.conv_tp (by convert Beq using 1; autosubst)) using 1
      autosubst
    )⟩
  | vB => throwError "expected a type closure, got{Lean.indentExpr vB}"

/-- Evaluate a term closure on a fresh variable. -/
partial def forceClosTm (d l : Q(Nat)) (vA : Q(Val $χ)) (vb : Q(Clos $χ)) :
    TypecheckerM ((v : Q(Val $χ)) × Q(∀ {E Γ A B b l'}, $d = Γ.length →
        ValEqTp E Γ $l $vA A → ClosEqTm E Γ $l l' A B $vb b →
        ValEqTm E ((A, $l) :: Γ) l' $v b B)) := do
  let key := (⟨d⟩, ⟨l⟩, ⟨vA⟩, ⟨vb⟩)
  if let some (v, pf) := (← get).forceClosTm[key]? then return ⟨v, pf⟩
  eventually (fun ⟨v, pf⟩ =>
    modify fun st => { st with forceClosTm := st.forceClosTm.insert key (v, pf) }) do
  let ⟨v, vpost⟩ ← evalClosTm q($l) q($vb) q(.neut (.bvar $d) $vA)
  return ⟨v, q(by as_aux_lemma =>
    introv deq vA vb
    replace vb := vb.wk vA.wf_tp
    replace vA := vA.wk vA.wf_tp
    have := NeutEqTm.bvar vA.wf_tp.wf_ctx (Lookup.zero ..)
    simp only [List.length_cons, ← deq, Nat.sub_zero, Nat.add_one_sub_one] at this
    have := ValEqTm.neut_tm vA this
    convert ($vpost vb this) using 1 <;> autosubst
  )⟩

partial def evalEl (va : Q(Val $χ)) : TypecheckerM ((v : Q(Val $χ)) ×
    Q(∀ {E Δ a l}, ValEqTm E Δ (l + 1) $va a (.univ l) →
      ValEqTp E Δ l $v (.el a))) := do
  let key := (⟨va⟩)
  if let some (v, pf) := (← get).evalEl[key]? then return ⟨v, pf⟩
  eventually (fun ⟨v, pf⟩ =>
    modify fun st => { st with evalEl := st.evalEl.insert key (v, pf) }) do
  match va with
  | ~q(.code $vA) =>
    return ⟨vA, q(by as_aux_lemma =>
      introv va
      have ⟨_, _, h, vA, eqt, eq⟩ := va.inv_code
      cases h
      apply vA.conv_tp
      have := eq.le_univMax
      symm
      apply EqTp.cong_el eqt |>.trans_tp
      apply EqTp.el_code (by omega) vA.wf_tp
    )⟩
  | ~q(.neut $na _) =>
    return ⟨q(.el $na), q(by as_aux_lemma =>
      introv va
      have ⟨_, na⟩ := va.inv_neut
      apply ValEqTp.el na
    )⟩
  | va => throwError "expected a normal form at type Univ, got{Lean.indentExpr va}"

partial def evalApp (vf va : Q(Val $χ)) : TypecheckerM ((v : Q(Val $χ)) ×
    Q(∀ {E Δ A B f a l l'},
      (E ∣ (A, l) :: Δ ⊢[l'] B) →
      ValEqTm E Δ (max l l') $vf f (.pi A B) →
      ValEqTm E Δ l $va a A →
      ValEqTm E Δ l' $v (.app B f a) (B.subst a.toSb))) := do
  let key := (⟨vf⟩, ⟨va⟩)
  if let some (v, pf) := (← get).evalApp[key]? then return ⟨v, pf⟩
  eventually (fun ⟨v, pf⟩ =>
    modify fun st => { st with evalApp := st.evalApp.insert key (v, pf) }) do
  match vf with
  | ~q(.lam $k $k' _ $vb) => do
    let ⟨v, vpost⟩ ← evalClosTm q($k) q($vb) q($va)
    return ⟨v, q(by as_aux_lemma =>
      introv hB vf va
      have ⟨_, _, _, _, _, vb, eqt, eq⟩ := vf.inv_lam
      have ⟨l₁, l₂, _, Aeq, Beq⟩ := eq.inv_pi
      have hl₁ : l₁ = $k := Aeq.wf_right.uniq_lvl vb.wf_tm.wf_binder
      subst l₁
      have hl₂ : l₂ = $k' := (Beq.wf_right.conv_binder Aeq).uniq_lvl vb.wf_tm.wf_tp
      subst l₂
      have hl₁' : l = $k := hB.wf_binder.uniq_lvl Aeq.wf_left
      subst l
      have hl₂' : l' = $k' := hB.uniq_lvl Beq.wf_left
      subst l'
      have := $vpost vb (va.conv_tp Aeq) |>.conv_tp (Beq.subst <| WfSb.toSb va.wf_tm).symm_tp
      apply this.conv_tm
      have b := vb.wf_tm |>.conv_binder Aeq.symm_tp |>.conv Beq.symm_tp
      apply (EqTm.app_lam b va.wf_tm).symm_tm.trans_tm
      apply EqTm.cong_app (EqTp.refl_tp b.wf_tp) _ (EqTm.refl_tm va.wf_tm)
      apply EqTm.symm_tm; apply eqt.trans_tm
      apply EqTm.symm_tm; gcongr
    )⟩
  | ~q(.neut $n (.pi $k $k' $vA $vB)) => do
    let ⟨vBa, vBpost⟩ ← evalClosTp q($k) q($vB) q($va)
    return ⟨q(.neut (.app $k $k' $vA $n $va) $vBa), q(by as_aux_lemma =>
      introv hB vf va
      have ⟨P, n⟩ := vf.inv_neut
      have ⟨_, _, _, vA, vB, eq⟩ := P.inv_pi
      have ⟨l₁, l₂, _, Aeq, Beq⟩ := eq.inv_pi
      have hl₁ : l₁ = $k := Aeq.wf_right.uniq_lvl vA.wf_tp
      subst l₁
      have hl₂ : l₂ = $k' := (Beq.wf_right.conv_binder Aeq).uniq_lvl vB.wf_tp
      subst l₂
      have hl₁' : l = $k := va.wf_tm.wf_tp.uniq_lvl Aeq.wf_left
      subst l
      have hl₂' : l' = $k' := hB.uniq_lvl Beq.wf_left
      subst l'
      have := $vBpost vB (va.conv_tp Aeq) |>.conv_tp (Beq.subst <| WfSb.toSb va.wf_tm).symm_tp
      apply ValEqTm.neut_tm this
      apply NeutEqTm.app hB (vA.conv_tp Aeq.symm_tp) n va
    )⟩
  | vf => throwError "expected a normal form at type Π, got{Lean.indentExpr vf}"

partial def evalFst (vp : Q(Val $χ)) : TypecheckerM ((v : Q(Val $χ)) ×
    Q(∀ {E Δ A B p l l'},
      (E ∣ (A, l) :: Δ ⊢[l'] B) →
      ValEqTm E Δ (max l l') $vp p (.sigma A B) →
      ValEqTm E Δ l $v (.fst A B p) A)) := do
  let key := (⟨vp⟩)
  if let some (v, pf) := (← get).evalFst[key]? then return ⟨v, pf⟩
  eventually (fun ⟨v, pf⟩ =>
    modify fun st => { st with evalFst := st.evalFst.insert key (v, pf) }) do
  match vp with
  | ~q(.pair $k $k' $v _) =>
    return ⟨v, q(by as_aux_lemma =>
      introv hB vp
      have ⟨_, A', B', f, s, v, _, eqt, eq⟩ := vp.inv_pair
      obtain ⟨l₁, l₂, _, Aeq, Beq⟩ := eq.inv_sigma
      have hl₁ : l₁ = $k := Aeq.wf_right.uniq_lvl v.wf_tm.wf_tp
      subst l₁
      have hl₁' : l = $k := hB.wf_binder.uniq_lvl Aeq.wf_left
      subst l
      have hl₂' : l' = l₂ := hB.uniq_lvl Beq.wf_left
      subst l'
      have : E ∣ Δ ⊢[$k] f ≡ Expr.fst A B p : A := by
        have ⟨m₁, m₂, _, A'', t, u, eq'⟩ := eqt.wf_right.inv_pair
        have ⟨m₁', m₂', _, Aeq', Beq'⟩ := eq'.inv_sigma
        have hm₁ : m₁' = $k := Aeq'.wf_left.uniq_lvl Aeq.wf_left
        subst m₁'
        have hm₁' : m₁ = $k := t.wf_tp.uniq_lvl Aeq'.wf_right
        subst m₁
        have hm₂ : m₂' = l₂ := Beq'.wf_left.uniq_lvl Beq.wf_left
        subst m₂'
        have hl₂_eq : $k' = l₂ :=
          (((Beq.wf_right.conv_binder Aeq).subst (WfSb.toSb v.wf_tm)).uniq_lvl
            ‹ValEqTm E Δ $k' _ s _›.wf_tm.wf_tp).symm
        subst l₂
        have hm₂' : m₂ = $k' :=
          ((Beq'.wf_right.conv_binder Aeq'
            |>.subst (WfSb.toSb t)).uniq_lvl u.wf_tp).symm
        subst m₂
        replace t := t.conv Aeq'.symm_tp
        replace u := u.conv <| Beq'.symm_tp.subst (WfSb.toSb t)
        apply EqTm.fst_pair Beq.wf_left t u |>.symm_tm.trans_tm
        gcongr
        apply EqTm.trans_tm _ eqt.symm_tm
        gcongr
      apply v.conv_nf (this.conv_eq Aeq) Aeq.symm_tp
    )⟩
  | ~q(.neut $n (.sigma $k $k' $vA $vB)) =>
    return ⟨q(.neut (.fst $k $k' $n) $vA), q(by as_aux_lemma =>
      introv hB vp
      have ⟨S, p⟩ := vp.inv_neut
      have ⟨_, _, _, vA, vB, eq⟩ := S.inv_sigma
      obtain ⟨l₁, l₂, _, Aeq, Beq⟩ := eq.inv_sigma
      have hl₁ : l₁ = $k := Aeq.wf_right.uniq_lvl vA.wf_tp
      subst l₁
      have hl₂ : l₂ = $k' := (Beq.wf_right.conv_binder Aeq).uniq_lvl vB.wf_tp
      subst l₂
      have hl₁' : l = $k := hB.wf_binder.uniq_lvl Aeq.wf_left
      subst l
      have hl₂' : l' = $k' := hB.uniq_lvl Beq.wf_left
      subst l'
      apply ValEqTm.neut_tm (vA.conv_tp Aeq.symm_tp) (NeutEqTm.fst hB p)
    )⟩
  | vp => throwError "expected a normal form at type Σ, got{Lean.indentExpr vp}"

partial def evalSnd (vp : Q(Val $χ)) : TypecheckerM ((v : Q(Val $χ)) ×
    Q(∀ {E Δ A B p l l'},
      (E ∣ (A, l) :: Δ ⊢[l'] B) →
      ValEqTm E Δ (max l l') $vp p (.sigma A B) →
      ValEqTm E Δ l' $v (.snd A B p) (B.subst (Expr.fst A B p).toSb))) := do
  let key := (⟨vp⟩)
  if let some (v, pf) := (← get).evalSnd[key]? then return ⟨v, pf⟩
  eventually (fun ⟨v, pf⟩ =>
    modify fun st => { st with evalSnd := st.evalSnd.insert key (v, pf) }) do
  match vp with
  | ~q(.pair $k $k' _ $w) =>
    return ⟨w, q(by as_aux_lemma =>
      introv hB vp
      have ⟨_, A', B', f, s, hf', w, eqt, eq⟩ := vp.inv_pair
      obtain ⟨l₁, l₂, _, Aeq, Beq⟩ := eq.inv_sigma
      have hl₁ : l₁ = $k := Aeq.wf_right.uniq_lvl hf'.wf_tm.wf_tp
      subst l₁
      have hl₁' : l = $k := hB.wf_binder.uniq_lvl Aeq.wf_left
      subst l
      have hl₂' : l' = l₂ := hB.uniq_lvl Beq.wf_left
      subst l'
      have ⟨m₁, m₂, _, A'', t, u, eq'⟩ := eqt.wf_right.inv_pair
      have ⟨m₁', m₂', _, Aeq', Beq'⟩ := eq'.inv_sigma
      have hm₁ : m₁' = $k := Aeq'.wf_left.uniq_lvl Aeq.wf_left
      subst m₁'
      have hm₁' : m₁ = $k := t.wf_tp.uniq_lvl Aeq'.wf_right
      subst m₁
      have hm₂ : m₂' = l₂ := Beq'.wf_left.uniq_lvl Beq.wf_left
      subst m₂'
      have hl₂_eq : $k' = l₂ :=
        (((Beq.wf_right.conv_binder Aeq).subst (WfSb.toSb hf'.wf_tm)).uniq_lvl w.wf_tm.wf_tp).symm
      subst l₂
      have hm₂' : m₂ = $k' :=
        ((Beq'.wf_right.conv_binder Aeq'
          |>.subst (WfSb.toSb t)).uniq_lvl u.wf_tp).symm
      subst m₂
      replace t := t.conv Aeq'.symm_tp
      replace u := u.conv <| Beq'.symm_tp.subst (WfSb.toSb t)
      have feq : E ∣ Δ ⊢[$k] f ≡ Expr.fst A B p : A := by
        apply EqTm.fst_pair Beq.wf_left t u |>.symm_tm.trans_tm
        gcongr
        apply EqTm.trans_tm _ eqt.symm_tm
        gcongr
      replace w := w.conv_tp <| Beq.symm_tp.subst_eq (EqSb.toSb feq)
      apply w.conv_tm
      apply EqTm.snd_pair Beq.wf_left t u |>.symm_tm.conv_eq
        (Beq'.wf_left.subst_eq (EqSb.toSb feq)) |>.trans_tm _
      apply EqTm.symm_tm
      apply EqTm.cong_snd (.refl_tp Aeq.wf_left) (.refl_tp Beq.wf_left)
      apply eqt.trans_tm
      apply EqTm.symm_tm; gcongr
    )⟩
  | ~q(.neut $n (.sigma $k $k' $vA $vB)) => do
    let ⟨vf, vfpost⟩ ← evalFst q($vp)
    let ⟨vBfst, vBpost⟩ ← evalClosTp q($k) q($vB) q($vf)
    return ⟨q(.neut (.snd $k $k' $n) $vBfst), q(by as_aux_lemma =>
      introv hB vp
      have ⟨S, p⟩ := vp.inv_neut
      have ⟨_, _, _, vA, vB, eq⟩ := S.inv_sigma
      have ⟨l₁, l₂, _, Aeq, Beq⟩ := eq.inv_sigma
      have hl₁ : l₁ = $k := Aeq.wf_right.uniq_lvl vA.wf_tp
      subst l₁
      have hl₂ : l₂ = $k' := (Beq.wf_right.conv_binder Aeq).uniq_lvl vB.wf_tp
      subst l₂
      have hl₁' : l = $k := hB.wf_binder.uniq_lvl Aeq.wf_left
      subst l
      have hl₂' : l' = $k' := hB.uniq_lvl Beq.wf_left
      subst l'
      apply ValEqTm.neut_tm
      . have vf := $vfpost hB vp
        exact $vBpost vB (vf.conv_tp Aeq) |>.conv_tp (Beq.subst <| WfSb.toSb vf.wf_tm).symm_tp
      . apply NeutEqTm.snd hB p
    )⟩
  | vp => throwError "expected a normal form at type Σ, got{Lean.indentExpr vp}"

partial def evalIdRec (l' : Q(Nat)) (cM : Q(Clos $χ)) (vr vh : Q(Val $χ)) :
    TypecheckerM ((v : Q(Val $χ)) × Q(∀ {E Δ A M t r u h l},
      Clos₂EqTp E Δ A l (.Id (A.subst Expr.wk) (t.subst Expr.wk) (.bvar 0)) l $l' $cM M →
      ValEqTm E Δ $l' $vr r (M.subst (.snoc t.toSb <| .refl t)) →
      ValEqTm E Δ l $vh h (.Id A t u) →
      ValEqTm E Δ $l' $v (.idRec t M r u h) (M.subst (.snoc u.toSb h)))) := do
  let key := (⟨l'⟩, ⟨cM⟩, ⟨vr⟩, ⟨vh⟩)
  if let some (v, pf) := (← get).evalIdRec[key]? then return ⟨v, pf⟩
  eventually (fun ⟨v, pf⟩ =>
    modify fun st => { st with evalIdRec := st.evalIdRec.insert key (v, pf) }) do
  match vh with
  | ~q(.refl $l $va) =>
    return ⟨vr, q(by as_aux_lemma =>
      introv cM vr vh
      have M := cM.wf_tp
      have ⟨_, _, _, va, eqt, eq⟩ := vh.inv_refl
      have ⟨Aeq, tw, uw⟩ := eq.inv_Id
      subst_vars
      have tu := tw.trans_tm uw.symm_tm
      have t := tu.wf_left
      have := tu.symm_tm
      apply vr.conv_nf
      . apply EqTm.symm_tm
        apply EqTm.trans_tm _ <| EqTm.idRec_refl t M vr.wf_tm
        apply EqTm.symm_tm
        apply EqTm.cong_idRec (.refl_tm t) (.refl_tp M) (.refl_tm vr.wf_tm) tu
        refine ?eq
        apply EqTm.trans_tm _ <| eqt.symm_tm.conv_eq _ <;> gcongr
      . apply M.subst_eq <| EqSb.snoc (EqSb.toSb tu) (.Id_bvar t) (autosubst% ?eq)
    )⟩
  | ~q(.neut $nh (.Id $l $vA $va $vb)) => do
    let ⟨vT, vTpost⟩ ← evalClos₂Tp q($l) q($l) q($cM) q($vb) q($vh)
    return ⟨q(.neut (.idRec $l $l' $vA $va $cM $vr $nh) $vT), q(by as_aux_lemma =>
      introv cM vr vh
      have ⟨vId, nh⟩ := vh.inv_neut
      have ⟨_, _, _, _, vA, va, vb, eq⟩ := vId.inv_Id
      have ⟨_, teq, ueq⟩ := eq.inv_Id
      subst_vars
      have wA := vb.wf_tm.uniq_tp ueq.wf_right
      replace vb := vb.conv_nf (ueq.symm_tm.conv_eq wA.symm_tp) wA
      have := $vTpost cM vb (autosubst% vh)
      apply ValEqTm.neut_tm this
      apply NeutEqTm.idRec (vA.conv_tp wA) (va.conv_tp wA |>.conv_tm teq.symm_tm) cM vr nh
    )⟩
  | vh => throwError "expected a normal form at type Id, got{Lean.indentExpr vh}"

end

/-- Evaluate a type in the identity evaluation environment. -/
def evalTpId (vΓ : Q(TpEnv $χ)) (T : Q(Expr $χ)) :
    TypecheckerM ((v : Q(Val $χ)) ×
      Q(∀ {E Γ l}, TpEnvEqCtx E $vΓ Γ → (E ∣ Γ ⊢[l] ($T)) →
        ValEqTp E Γ l $v $T)) := do
  -- TODO: WHNF `toEnv`? I think not; it will need WHNFing later anyway
  -- (WHNF doesn't eval the args). Lean essentially forces us to lazily WHNF.
  let ⟨vT, vTpost⟩ ← evalTp q(($vΓ).toEnv) q(($vΓ).toLvls) q($T)
  return ⟨vT, q(by as_aux_lemma =>
    introv vΓ T
    convert ($vTpost vΓ.toEnv_wf vΓ.toLvls_eq T) using 1; autosubst
  )⟩

/-- Evaluate a term in the identity evaluation environment. -/
def evalTmId (vΓ : Q(TpEnv $χ)) (t : Q(Expr $χ)) :
    TypecheckerM ((v : Q(Val $χ)) ×
      Q(∀ {E Γ A l}, TpEnvEqCtx E $vΓ Γ → (E ∣ Γ ⊢[l] ($t) : A) →
        ValEqTm E Γ l $v $t A)) := do
  let ⟨vt, vtpost⟩ ← evalTm q(($vΓ).toEnv) q(($vΓ).toLvls) q($t)
  return ⟨vt, q(by as_aux_lemma =>
    introv vΓ t
    convert ($vtpost vΓ.toEnv_wf vΓ.toLvls_eq t) using 1 <;> autosubst
  )⟩

end SynthLean
