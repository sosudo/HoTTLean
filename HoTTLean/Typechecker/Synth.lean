import HoTTLean.Typechecker.Equate
import HoTTLean.Frontend.Checked

/-! ## Typechecker

This module contains the top-level typechecker implementation.

For now it is specialized to axioms named by `Lean.Name`. -/

namespace SynthLean
open Qq

def traceClsTypechecker : Lean.Name := `SynthLean.Typechecker

initialize
  Lean.registerTraceClass traceClsTypechecker

partial def lookupVar (vΓ : Q(TpEnv Lean.Name)) (i : Q(Nat)) :
    Lean.MetaM ((vA : Q(Val Lean.Name)) × (l : Q(Nat)) ×
      Q(∀ {E Γ}, TpEnvEqCtx E $vΓ Γ → ∃ A,
        ValEqTp E Γ $l $vA A ∧ Lookup Γ $i A $l)) :=
  match i, vΓ with
  | _, ~q([]) => throwError "bvar {i} out of range in type environment{Lean.indentExpr vΓ}"
  | ~q(.zero), ~q(($vA, $l) :: _) => do
    return ⟨q($vA), q($l), q(by as_aux_lemma =>
      introv vΓ
      simp +zetaDelta only at vΓ
      rcases vΓ with _ | ⟨vΓ, vA⟩
      exact ⟨_, vA.wk vA.wf_tp, Lookup.zero ..⟩
    )⟩
  | ~q($i' + 1), ~q(_ :: $vΓ') => do
    let ⟨vA, l, pf⟩ ← lookupVar q($vΓ') q($i')
    return ⟨q($vA), q($l), q(by as_aux_lemma =>
      introv vΓ
      simp +zetaDelta only at vΓ ⊢
      rcases vΓ with _ | ⟨vΓ', vB⟩
      have ⟨_, vA, lk⟩ := $pf vΓ'
      exact ⟨_, vA.wk vB.wf_tp, lk.succ ..⟩
    )⟩

partial def lookupAxiom (E : Q(Axioms Lean.Name)) (c : Q(Lean.Name)) : Lean.MetaM
    ((A : Q(Expr Lean.Name)) × (l : Q(Nat)) × Q(∃ h, $E $c = some ⟨($A, $l), h⟩) ⊕
      Q($E $c = none)) := do
  match E with
  | ~q(.empty _) => return .inr q(by rfl)
  | ~q(Axioms.snoc $E' $l $c' $A $l_le $A_cl) =>
    let b : Q(Bool) ← Lean.Meta.whnf q(decide ($c' = $c))
    have : $b =Q decide ($c' = $c) := .unsafeIntro
    match b with
    | ~q(true) =>
      return Sum.inl ⟨q($A), q($l), q(by as_aux_lemma =>
        have : $c' = $c := by rwa [decide_eq_true_iff] at *
        simp +zetaDelta [this, ($A_cl), ($l_le)]
      )⟩
    | ~q(false) =>
      match ← lookupAxiom q($E') q($c) with
      | .inl ⟨A, l, h⟩ =>
        return .inl ⟨A, l, q(by as_aux_lemma =>
          have : $c' ≠ $c := by rwa [decide_eq_false_iff_not] at *
          have ⟨h, eq⟩ := $h
          refine ⟨h, ?_⟩
          simpa +zetaDelta [CheckedAx.snocAxioms, Axioms.snoc, this.symm] using eq
        )⟩
      | .inr h =>
        return .inr q(by as_aux_lemma =>
          have : $c' ≠ $c := by rwa [decide_eq_false_iff_not] at *
          simpa +zetaDelta [CheckedAx.snocAxioms, Axioms.snoc, this.symm] using $h
        )
    | _ =>
      throwError "could not determine whether\
          {Lean.indentExpr q($c') |>.nest 2}\
        {Lean.indentD "="}\
          {Lean.indentExpr c |>.nest 2}"
  | ~q(CheckedAx.snocAxioms _) =>
    let E' : Q(Axioms Lean.Name) ← Lean.Meta.unfoldDefinition E
    have : $E' =Q $E := .unsafeIntro
    match ← lookupAxiom E' c with
    | .inl ⟨A, l, h⟩ => return .inl ⟨A, l, q($h)⟩
    | .inr h => return .inr q($h)
  | _ => throwError "unsupported axiom environment{Lean.indentExpr E}"

partial def checkAxiomsLe (E E' : Q(Axioms Lean.Name)) : Lean.MetaM Q($E ≤ $E') := do
  match E with
  | ~q(.empty _) => return q(($E').empty_le)
  | ~q(Axioms.snoc $E₀ $l' $c' $A' $l_le $A_cl) =>
    let le ← checkAxiomsLe q($E₀) q($E')
    let .inl ⟨A, l, En⟩ ← lookupAxiom q($E') q($c')
      | throwError "could not prove that '{c'}' is contained in{Lean.indentExpr E'}"
    let ⟨_⟩ ← assertDefEqQ q($A) q($A')
    let ⟨_⟩ ← assertDefEqQ q($l) q($l')
    return q(by as_aux_lemma =>
      dsimp +zetaDelta only [CheckedAx.snocAxioms]
      have ⟨_, h⟩ := $En
      apply Axioms.snoc_le $le _ _ _ _ _ h
    )
  | ~q(CheckedAx.snocAxioms _) =>
    let E ← Lean.Meta.unfoldDefinition E
    checkAxiomsLe E E'
  | _ =>
    throwError "could not prove\
        {Lean.indentExpr E |>.nest 2}\
      {Lean.indentD "≤"}\
        {Lean.indentExpr E' |>.nest 2}"

/-- Synthesize the universe level of an expression given the context levels,
handling `CheckedDef.val` and `CheckedAx.val` in O(1) without unfolding their bodies. -/
partial def evalSynthLvlFast (lvls : Q(List Nat)) (e' : Q(Expr Lean.Name)) :
    Lean.MetaM ((l : Q(Nat)) × Q(synthLvl.go $lvls $e' = $l)) := do
  match e' with
  | ~q(@CheckedDef.val _ $E' $defn) =>
    let l : Q(Nat) ← Lean.Meta.whnf q(($defn).l)
    have : $l =Q ($defn).l := .unsafeIntro
    return ⟨l, q(by
      rw [synthLvl_go_of_isClosed _ ($defn).wf_val.isClosed]
      exact ($defn).wf_val.lvl_eq_synthLvl.symm)⟩
  | ~q(CheckedAx.val $ax) =>
    let l : Q(Nat) ← Lean.Meta.whnf q(($ax).l)
    have : $l =Q ($ax).l := .unsafeIntro
    return ⟨l, q(by
      rw [synthLvl_go_of_isClosed _ ($ax).wf_val.isClosed]
      exact ($ax).wf_val.lvl_eq_synthLvl.symm)⟩
  | ~q(.ax _ $A) =>
    let ⟨l, hl⟩ ← evalSynthLvlFast lvls A
    return ⟨l, q(by rw [synthLvl.go]; exact $hl)⟩
  | ~q(.bvar $i) =>
    let l : Q(Nat) ← Lean.Meta.whnf q(($lvls)[$i]?.getD default)
    have : $l =Q ($lvls)[$i]?.getD default := .unsafeIntro
    return ⟨l, q(rfl)⟩
  | ~q(.pi $A $B) | ~q(.sigma $A $B) =>
    let ⟨k, hk⟩ ← evalSynthLvlFast lvls A
    let ⟨k', hk'⟩ ← evalSynthLvlFast q($k :: $lvls) B
    let l : Q(Nat) ← Lean.Meta.whnf q(max $k $k')
    have : $l =Q max $k $k' := .unsafeIntro
    return ⟨l, q(by
      rw [synthLvl.go]
      exact congrArg₂ max $hk ((congrArg (fun x => synthLvl.go (x :: $lvls) $B) $hk).trans $hk'))⟩
  | ~q(.Id $A _ _) =>
    let ⟨l, hl⟩ ← evalSynthLvlFast lvls A
    return ⟨l, q(by rw [synthLvl.go]; exact $hl)⟩
  | ~q(.lam $A $b) =>
    let ⟨k, hk⟩ ← evalSynthLvlFast lvls A
    let ⟨k', hk'⟩ ← evalSynthLvlFast q($k :: $lvls) b
    let l : Q(Nat) ← Lean.Meta.whnf q(max $k $k')
    have : $l =Q max $k $k' := .unsafeIntro
    return ⟨l, q(by
      rw [synthLvl.go]
      exact congrArg₂ max $hk ((congrArg (fun x => synthLvl.go (x :: $lvls) $b) $hk).trans $hk'))⟩
  | ~q(.app $B _ $a) =>
    let ⟨k, hk⟩ ← evalSynthLvlFast lvls a
    let ⟨l, hl⟩ ← evalSynthLvlFast q($k :: $lvls) B
    return ⟨l, q(by
      rw [synthLvl.go]
      exact (congrArg (fun x => synthLvl.go (x :: $lvls) $B) $hk).trans $hl)⟩
  | ~q(.pair _ $t $u) =>
    let ⟨k, hk⟩ ← evalSynthLvlFast lvls t
    let ⟨k', hk'⟩ ← evalSynthLvlFast lvls u
    let l : Q(Nat) ← Lean.Meta.whnf q(max $k $k')
    have : $l =Q max $k $k' := .unsafeIntro
    return ⟨l, q(by rw [synthLvl.go]; exact congrArg₂ max $hk $hk')⟩
  | ~q(.fst $A _ _) =>
    let ⟨l, hl⟩ ← evalSynthLvlFast lvls A
    return ⟨l, q(by rw [synthLvl.go]; exact $hl)⟩
  | ~q(.snd $A $B _) =>
    let ⟨k, hk⟩ ← evalSynthLvlFast lvls A
    let ⟨l, hl⟩ ← evalSynthLvlFast q($k :: $lvls) B
    return ⟨l, q(by
      rw [synthLvl.go]
      exact (congrArg (fun x => synthLvl.go (x :: $lvls) $B) $hk).trans $hl)⟩
  | ~q(.refl $t) =>
    let ⟨l, hl⟩ ← evalSynthLvlFast lvls t
    return ⟨l, q(by rw [synthLvl.go]; exact $hl)⟩
  | ~q(.idRec _ _ $r _ _) =>
    let ⟨l, hl⟩ ← evalSynthLvlFast lvls r
    return ⟨l, q(by rw [synthLvl.go]; exact $hl)⟩
  | ~q(.univ $n) =>
    let l : Q(Nat) ← Lean.Meta.whnf q($n + 1)
    have : $l =Q $n + 1 := .unsafeIntro
    return ⟨l, q(rfl)⟩
  | ~q(.el $a) =>
    let ⟨k, hk⟩ ← evalSynthLvlFast lvls a
    let l : Q(Nat) ← Lean.Meta.whnf q($k - 1)
    have : $l =Q $k - 1 := .unsafeIntro
    return ⟨l, q(by rw [synthLvl.go]; exact congrArg (· - 1) $hk)⟩
  | ~q(.code $A) =>
    let ⟨k, hk⟩ ← evalSynthLvlFast lvls A
    let l : Q(Nat) ← Lean.Meta.whnf q($k + 1)
    have : $l =Q $k + 1 := .unsafeIntro
    return ⟨l, q(by rw [synthLvl.go]; exact congrArg (· + 1) $hk)⟩
  | e =>
    let l : Q(Nat) ← Lean.Meta.whnf q(synthLvl.go $lvls $e)
    have : $l =Q synthLvl.go $lvls $e := .unsafeIntro
    return ⟨l, q(rfl)⟩

mutual
variable (E : Q(Axioms Lean.Name)) (Ewf : Q(($E).Wf))

partial def checkTp (vΓ : Q(TpEnv Lean.Name)) (l : Q(Nat)) (T : Q(Expr Lean.Name)) :
    TypecheckerM Q(∀ {Γ}, TpEnvEqCtx $E $vΓ Γ → $E ∣ Γ ⊢[$l] ($T)) :=
  Lean.withTraceNode (ε := Lean.Exception) traceClsTypechecker (fun
    | .ok _ => return m!"✅️ {vΓ} ⊢[{l}] {T}"
    | .error _ => return m!"❌️ {vΓ} ⊢[{l}] {T}") do
  let key := (⟨vΓ⟩, ⟨l⟩, ⟨T⟩)
  if let some pf := (← get).checkTp[key]? then return pf
  eventually (fun pf =>
    modify fun st => { st with checkTp := st.checkTp.insert key pf }) do
  match T with
  | ~q(.pi $A $B) => do
    let ⟨k, _⟩ ← evalSynthLvlFast q(($vΓ).toLvls) q($A)
    let ⟨k', _⟩ ← evalSynthLvlFast q($k :: ($vΓ).toLvls) q($B)
    let leq ← equateNat q($l) q(max $k $k')
    let Awf ← checkTp q($vΓ) q($k) q($A)
    let ⟨vA, vAeq⟩ ← evalTpId q($vΓ) q($A)
    let Bwf ← checkTp q(($vA, $k) :: $vΓ) q($k') q($B)
    return q(by as_aux_lemma =>
      introv vΓ
      subst_vars
      apply WfTp.pi <| $Bwf <| vΓ.snoc <| $vAeq vΓ <| $Awf vΓ
    )
  | ~q(.sigma $A $B) => do
    let ⟨k, _⟩ ← evalSynthLvlFast q(($vΓ).toLvls) q($A)
    let ⟨k', _⟩ ← evalSynthLvlFast q($k :: ($vΓ).toLvls) q($B)
    let leq ← equateNat q($l) q(max $k $k')
    let Awf ← checkTp q($vΓ) q($k) q($A)
    let ⟨vA, vAeq⟩ ← evalTpId q($vΓ) q($A)
    let Bwf ← checkTp q(($vA, $k) :: $vΓ) q($k') q($B)
    return q(by as_aux_lemma =>
      introv vΓ
      subst_vars
      apply WfTp.sigma <| $Bwf <| vΓ.snoc <| $vAeq vΓ <| $Awf vΓ
    )
  | ~q(.Id $A $a $b) => do
    let Awf ← checkTp q($vΓ) q($l) q($A)
    let ⟨vA, vAeq⟩ ← evalTpId q($vΓ) q($A)
    let awf ← checkTm q($vΓ) q($l) q($vA) q($a)
    let bwf ← checkTm q($vΓ) q($l) q($vA) q($b)
    return q(fun vΓ =>
      have := $vAeq vΓ ($Awf vΓ)
      WfTp.Id ($awf vΓ this) ($bwf vΓ this))
  | ~q(.univ $n) => do
    let ln ← equateNat q($l) q($n + 1)
    let nmax ← ltNat q($n) q(univMax)
    return q(by as_aux_lemma =>
      introv vΓ
      subst_vars
      apply WfTp.univ vΓ.wf_ctx $nmax
    )
  | ~q(.el $a) => do
    let lmax ← ltNat q($l) q(univMax)
    let awf ← checkTm q($vΓ) q($l + 1) q(.univ $l) q($a)
    return q(by as_aux_lemma =>
      introv vΓ
      simp +zetaDelta only
      apply WfTp.el <| $awf vΓ (ValEqTp.univ vΓ.wf_ctx $lmax)
    )
  | T => throwError "expected a type, got{Lean.indentExpr T}"

partial def checkTm (vΓ : Q(TpEnv Lean.Name)) (l : Q(Nat))
    (vT : Q(Val Lean.Name)) (t : Q(Expr Lean.Name)) :
    TypecheckerM Q(∀ {Γ T}, TpEnvEqCtx $E $vΓ Γ → ValEqTp $E Γ $l $vT T →
      $E ∣ Γ ⊢[$l] ($t) : T) := do
  Lean.withTraceNode (ε := Lean.Exception) traceClsTypechecker (fun
    | .ok _ => return m!"✅️ {vΓ} ⊢[{l}] {t} ⇐ {vT}"
    | .error _ => return m!"❌️ {vΓ} ⊢[{l}] {t} ⇐ {vT}") do
  let key := (⟨vΓ⟩, ⟨l⟩, ⟨vT⟩, ⟨t⟩)
  if let some pf := (← get).checkTm[key]? then return pf
  eventually (fun pf =>
    modify fun st => { st with checkTm := st.checkTm.insert key pf }) do
  /- We could do something more bidirectional,
  but all terms synthesize (thanks to extensive annotations). -/
  let ⟨vU, tU⟩ ← synthTm q($vΓ) q($l) q($t)
  let eq ← equateTp q(($vΓ).length) q($l) q($vU) q($vT)
  return q(by as_aux_lemma =>
    introv vΓ vT
    have ⟨_, vU, t⟩ := $tU vΓ
    apply t.conv <| $eq vΓ.length_eq vU vT
  )

-- TODO: infer rather than check universe level?
partial def synthTm (vΓ : Q(TpEnv Lean.Name)) (l : Q(Nat)) (t : Q(Expr Lean.Name)) :
    TypecheckerM ((vT : Q(Val Lean.Name)) × Q(∀ {Γ}, TpEnvEqCtx $E $vΓ Γ →
      ∃ T, ValEqTp $E Γ $l $vT T ∧ ($E ∣ Γ ⊢[$l] ($t) : T))) :=
  Lean.withTraceNode (ε := Lean.Exception) traceClsTypechecker (fun
    | .ok ⟨vT, _⟩ => return m!"✅️ {vΓ} ⊢[{l}] {t} ⇒ {vT}"
    | .error _ => return m!"❌️ {vΓ} ⊢[{l}] {t} ⇒ _") do
  let key := (⟨vΓ⟩, ⟨l⟩, ⟨t⟩)
  if let some (v, pf) := (← get).synthTm[key]? then return ⟨v, pf⟩
  eventually (fun ⟨v, pf⟩ =>
    modify fun st => { st with synthTm := st.synthTm.insert key (v, pf) }) do
  match t with
  | ~q(@CheckedDef.val _ $E' $defn) => do
    -- Ensure the definition uses a subset of the available axioms.
    let le ← checkAxiomsLe q($E') q($E)
    let _ ← equateNat q($l) q(($defn).l)
    return ⟨q(($defn).nfTp), q(by as_aux_lemma =>
      introv vΓ; have Γwf := vΓ.wf_ctx; clear vΓ
      subst_vars
      induction Γ
      . exact ⟨_, ($defn).wf_nfTp.of_axioms_le $le, ($defn).wf_val.of_axioms_le $le⟩
      . rename_i ih
        have B := Γwf.inv_snoc
        have ⟨_, vA, t⟩ := ih B.wf_ctx
        refine ⟨_, vA.wk B, ?_⟩
        convert t.subst (WfSb.wk B) using 1
        rw [Expr.subst_of_isClosed _ ($defn).wf_val.isClosed]
    )⟩
  | ~q(CheckedAx.val $ax) => do
    let le ← checkAxiomsLe q(($ax).snocAxioms) q($E)
    let _ ← equateNat q($l) q(($ax).l)
    return ⟨q(($ax).nfTp), q(by as_aux_lemma =>
      introv vΓ; have Γwf := vΓ.wf_ctx; clear vΓ
      subst_vars
      have le' := Trans.trans ($ax).le_snocAxioms $le
      induction Γ
      . exact ⟨_, ($ax).wf_nfTp.of_axioms_le le', ($ax).wf_val.of_axioms_le $le⟩
      . rename_i ih
        have B := Γwf.inv_snoc
        have ⟨_, vA, t⟩ := ih B.wf_ctx
        refine ⟨_, vA.wk B, ?_⟩
        have := t.subst (WfSb.wk B)
        rwa [Expr.subst_of_isClosed _ ($ax).wf_val.isClosed] at this
    )⟩
  | ~q(.ax $c $A) => do
    let .inl ⟨A', l', get⟩ ← lookupAxiom q($E) q($c)
      | throwError "could not find constant '{c}' in environment{Lean.indentExpr E}"
    let leq ← equateNat q($l) q($l')
    -- TODO: relax to a defeq check?
    let ⟨_⟩ ← assertDefEqQ q($A) q($A')
    -- NOTE: could also evaluate in empty environment here and then weaken `ValEqTp`;
    -- I think it makes no difference.
    let ⟨vA, vApost⟩ ← evalTpId q($vΓ) q($A)
    return ⟨vA, q(by as_aux_lemma =>
      introv vΓ
      subst_vars
      have ⟨_, Ec⟩ := $get
      have := $vApost vΓ (($Ewf).atCtx vΓ.wf_ctx Ec)
      refine ⟨_, this, .ax vΓ.wf_ctx Ec this.wf_tp⟩
    )⟩
  | ~q(.bvar $i) => do
    let ⟨vA, m, lk⟩ ← lookupVar q($vΓ) q($i)
    let lm ← equateNat q($l) q($m)
    return ⟨vA, q(by as_aux_lemma =>
      introv vΓ
      have ⟨_, vA, lk⟩ := $lk vΓ
      subst_vars
      exact ⟨_, vA, WfTm.bvar vΓ.wf_ctx lk⟩
    )⟩
  | ~q(.lam $A $b) => do
    let ⟨k, _⟩ ← evalSynthLvlFast q(($vΓ).toLvls) q($A)
    let ⟨k', _⟩ ← evalSynthLvlFast q($k :: ($vΓ).toLvls) q($b)
    let Awf ← checkTp q($vΓ) q($k) q($A)
    let ⟨vA, vAeq⟩ ← evalTpId q($vΓ) q($A)
    let ⟨vB, bB⟩ ← synthTm q(($vA, $k) :: $vΓ) q($k') q($b)
    let lmax ← equateNat q($l) q(max $k $k')
    return ⟨q(.pi $k $k' $vA (.of_val ($vΓ).toEnv $vB)), q(by as_aux_lemma =>
      introv vΓ
      subst_vars
      have A := $Awf vΓ
      have vA := $vAeq vΓ A
      have ⟨B, vB, b⟩ := $bB (vΓ.snoc vA)
      refine ⟨.pi $A B, ?_, WfTm.lam b⟩
      apply ValEqTp.pi vA
      convert ClosEqTp.clos_val_tp vΓ.toEnv_wf _ vB using 1
      . autosubst
      . autosubst; apply EqTp.refl_tp A
    )⟩
  | ~q(.app $B $f $a) => do
    let ⟨k, _⟩ ← evalSynthLvlFast q(($vΓ).toLvls) q($a)
    let ⟨vA, vApost⟩ ← synthTm q($vΓ) q($k) q($a)
    let Bwf ← checkTp q(($vA, $k) :: $vΓ) q($l) q($B)
    let fwf ← checkTm q($vΓ) q(max $k $l)
      q(.pi $k $l $vA (.of_expr ($vΓ).toEnv ($vΓ).toLvls $B)) q($f)
    let ⟨va, vaeq⟩ ← evalTmId q($vΓ) q($a)
    let ⟨vBa, vBaeq⟩ ← evalTp q($va :: ($vΓ).toEnv) q($k :: ($vΓ).toLvls) q($B)
    return ⟨vBa, q(by as_aux_lemma =>
      introv vΓ
      have ⟨_, vA, a⟩ := $vApost vΓ
      have B := $Bwf <| vΓ.snoc vA
      have f := $fwf vΓ <| ValEqTp.pi vA <|
        ClosEqTp.clos_tp vΓ.toEnv_wf vΓ.toLvls_eq
          (by convert EqTp.refl_tp a.wf_tp using 1; autosubst) B
      have va := $vaeq vΓ a
      have := vΓ.toEnv_wf.snoc va.wf_tm.wf_tp (by convert va using 1; autosubst)
      refine ⟨_, $vBaeq this (by simp [vΓ.toLvls_eq]) B, ?_⟩
      convert WfTm.app B (autosubst% f) a using 1 <;> simp +zetaDelta only [autosubst]
    )⟩
  | ~q(.pair $B $f $s) => do
    let ⟨k, _⟩ ← evalSynthLvlFast q(($vΓ).toLvls) q($f)
    let ⟨k', _⟩ ← evalSynthLvlFast q(($vΓ).toLvls) q($s)
    let lmax ← equateNat q($l) q(max $k $k')
    let ⟨vA, fA⟩ ← synthTm q($vΓ) q($k) q($f)
    let Bwf ← checkTp q(($vA, $k) :: $vΓ) q($k') q($B)
    let ⟨vf, vfpost⟩ ← evalTmId q($vΓ) q($f)
    let ⟨vBf, vBfpost⟩ ← evalTp q($vf :: ($vΓ).toEnv) q($k :: ($vΓ).toLvls) q($B)
    let swf ← checkTm q($vΓ) q($k') q($vBf) q($s)
    return ⟨q(.sigma $k $k' $vA (.of_expr ($vΓ).toEnv ($vΓ).toLvls $B)), q(by as_aux_lemma =>
      introv vΓ
      subst_vars
      have ⟨_, vA, f⟩ := $fA vΓ
      have B := $Bwf <| vΓ.snoc vA
      have vf := $vfpost vΓ f
      have vBf := $vBfpost (vΓ.toEnv_wf.snoc f.wf_tp (by convert vf using 1; autosubst))
        (by simp [vΓ.toLvls_eq]) B
      have s := $swf vΓ vBf
      have := ValEqTp.sigma vA <|
        ClosEqTp.clos_tp vΓ.toEnv_wf vΓ.toLvls_eq
          (by convert EqTp.refl_tp vA.wf_tp using 1; autosubst) B
      refine ⟨_, this, ?_⟩
      simp +zetaDelta only [autosubst]
      apply WfTm.pair B f s
    )⟩
  | ~q(.fst $A $B $p) => do
    let ⟨k', _⟩ ← evalSynthLvlFast q($l :: ($vΓ).toLvls) q($B)
    let Awf ← checkTp q($vΓ) q($l) q($A)
    let ⟨vA, vApost⟩ ← evalTpId q($vΓ) q($A)
    let Bwf ← checkTp q(($vA, $l) :: $vΓ) q($k') q($B)
    let pwf ← checkTm q($vΓ) q(max $l $k')
      q(.sigma $l $k' $vA (.of_expr ($vΓ).toEnv ($vΓ).toLvls $B)) q($p)
    return ⟨vA, q(by as_aux_lemma =>
      introv vΓ
      have A := $Awf vΓ
      have vA := $vApost vΓ A
      have B := $Bwf <| vΓ.snoc vA
      have p := $pwf vΓ <| ValEqTp.sigma vA <|
        ClosEqTp.clos_tp vΓ.toEnv_wf vΓ.toLvls_eq
          (by convert EqTp.refl_tp vA.wf_tp using 1; autosubst) B
      refine ⟨_, vA, ?_⟩
      simp +zetaDelta only [autosubst] at p ⊢
      apply WfTm.fst B p
    )⟩
  | ~q(.snd $A $B $p) => do
    let ⟨k, _⟩ ← evalSynthLvlFast q(($vΓ).toLvls) q($A)
    let Awf ← checkTp q($vΓ) q($k) q($A)
    let ⟨vA, vApost⟩ ← evalTpId q($vΓ) q($A)
    let Bwf ← checkTp q(($vA, $k) :: $vΓ) q($l) q($B)
    let pwf ← checkTm q($vΓ) q(max $k $l)
      q(.sigma $k $l $vA (.of_expr ($vΓ).toEnv ($vΓ).toLvls $B)) q($p)
    let ⟨vp, vppost⟩ ← evalTmId q($vΓ) q($p)
    let ⟨vf, vfpost⟩ ← evalFst q($vp)
    let ⟨vBf, vBfpost⟩ ← evalTp q($vf :: ($vΓ).toEnv) q($k :: ($vΓ).toLvls) q($B)
    return ⟨vBf, q(by as_aux_lemma =>
      introv vΓ
      have A := $Awf vΓ
      have vA := $vApost vΓ A
      have B := $Bwf <| vΓ.snoc vA
      have p := $pwf vΓ <| ValEqTp.sigma vA <|
        ClosEqTp.clos_tp vΓ.toEnv_wf vΓ.toLvls_eq
          (by convert EqTp.refl_tp vA.wf_tp using 1; autosubst) B
      have vp := $vppost vΓ p
      have vf := $vfpost (by convert B using 1; autosubst) vp
      have vBf := $vBfpost (vΓ.toEnv_wf.snoc vf.wf_tm.wf_tp (by convert vf using 1; autosubst))
        (by simp [vΓ.toLvls_eq]) B
      refine ⟨_, vBf, ?_⟩
      simp +zetaDelta only [autosubst] at p ⊢
      apply WfTm.snd B p
    )⟩
  | ~q(.refl $a) => do
    let ⟨vA, vApost⟩ ← synthTm q($vΓ) q($l) q($a)
    let ⟨va, vapost⟩ ← evalTmId q($vΓ) q($a)
    return ⟨q(.Id $l $vA $va $va), q(by as_aux_lemma =>
      introv vΓ
      have ⟨_, vA, a⟩ := $vApost vΓ
      have va := $vapost vΓ a
      refine ⟨_, ValEqTp.Id vA va va, WfTm.refl a⟩
    )⟩
  | ~q(.idRec $a $M $r $b $h) => do
    let ⟨k, _⟩ ← evalSynthLvlFast q(($vΓ).toLvls) q($a)
    let ⟨vA, vApost⟩ ← synthTm q($vΓ) q($k) q($a)
    let ⟨va, vapost⟩ ← evalTmId q($vΓ) q($a)
    let Mwf ← checkTp
      q((.Id $k $vA $va (.neut (.bvar ($vΓ).length) $vA), $k) :: ($vA, $k) :: $vΓ) q($l) q($M)
    let ⟨vMa, vMapost⟩ ← evalTp q((.refl $k $va) :: $va :: ($vΓ).toEnv)
      q($k :: $k :: ($vΓ).toLvls) q($M)
    let rwf ← checkTm q($vΓ) q($l) q($vMa) q($r)
    let bwf ← checkTm q($vΓ) q($k) q($vA) q($b)
    let ⟨vb, vbpost⟩ ← evalTmId q($vΓ) q($b)
    let hwf ← checkTm q($vΓ) q($k) q(.Id $k $vA $va $vb) q($h)
    let ⟨vh, vhpost⟩ ← evalTmId q($vΓ) q($h)
    let ⟨vMb, vMbpost⟩ ← evalTp q($vh :: $vb :: ($vΓ).toEnv) q($k :: $k :: ($vΓ).toLvls) q($M)
    return ⟨q($vMb), q(by as_aux_lemma =>
      introv vΓ
      have ⟨_, vA, a⟩ := $vApost vΓ
      have va := $vapost vΓ a
      have := ValEqTp.Id_bvar vA va
      rw [← vΓ.length_eq] at this
      have M := $Mwf (vΓ.snoc vA |>.snoc this)
      have := vΓ.toEnv_wf
        |>.snoc a.wf_tp (autosubst% va)
        |>.snoc (WfTp.Id_bvar a) (autosubst% ValEqTm.refl va)
      have vMa := $vMapost this (by simp [vΓ.toLvls_eq]) M
      have r := $rwf vΓ vMa
      have b := $bwf vΓ vA
      have vb := $vbpost vΓ b
      have h := $hwf vΓ (ValEqTp.Id vA va vb)
      have vh := $vhpost vΓ h
      have := vΓ.toEnv_wf
        |>.snoc a.wf_tp (autosubst% vb)
        |>.snoc (WfTp.Id_bvar a) (autosubst% vh)
      have vMb := $vMbpost this (by simp [vΓ.toLvls_eq]) M
      refine ⟨_, vMb, .idRec M r h⟩
    )⟩
  | ~q(.code $A) => do
    -- TODO: WHNF `l`? See comment at `evalTp`.
    let ~q(.succ $k) := l | throwError "expected _+1, got{Lean.indentExpr l}"
    let lmax ← ltNat q($k) q(univMax)
    let Awf ← checkTp q($vΓ) q($k) q($A)
    return ⟨q(.univ $k), q(by as_aux_lemma =>
      introv vΓ
      exact ⟨_, ValEqTp.univ vΓ.wf_ctx $lmax, WfTm.code $lmax ($Awf vΓ)⟩
    )⟩
  | t =>
    throwError "expected a term, got{Lean.indentExpr t}"
end

end SynthLean
