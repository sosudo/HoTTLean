import HoTTLean.Frontend.Commands

/-! Test basic typechecker functionality. -/

/-! ## Declaring theories -/

declare_theory mltt

declare_theory anothertt

/-! ## Universes -/

mltt def tp_univ : Type 1 := Type 0

/-! ## Functions -/

mltt def tp_pi_nondep : Type 1 := Type 0 → Type 0

mltt def tm_lam_nondep : Type 0 → Type 0 := fun x => x

mltt def tp_pi : Type 1 := (A : Type 0) → A → A

mltt def tm_lam : (A : Type 0) → A → A := fun _ a => a

mltt def tm_app : (A : Type 0) → A → (A → A) → A := fun _ a f => f a

/-! ## Products -/

mltt def tp_sigma : Type 1 :=
  (A : Type) × A

mltt def tp_sigma_partial : (A : Type) → (B : A → Type) → Type :=
  @Sigma

mltt def tm_pair_nondep : (_ : Type 1) × Type 1 :=
  ⟨Type 0, Type 0⟩

-- Noncomputable due to Lean issue https://github.com/leanprover/lean4/issues/9692
mltt noncomputable def tm_pair : (A : Type 2) × A :=
  ⟨Type 1, Type 0⟩

mltt def tm_fst : Type 2 :=
  { fst := Type 1, snd := Type 0 : (A : Type 2) × A }.fst

mltt def tm_snd : Type 1 :=
  { fst := Type 1, snd := Type 0 : (A : Type 2) × A }.snd

/-! ## Identity types -/

mltt def tp_id : Type 2 :=
  @Identity (Type 1) Type Type

mltt def tm_refl : @Identity (Type 1) Type Type :=
  @Identity.refl (Type 1) Type

mltt noncomputable def tm_idRec (A B : Type) (eq : @Identity Type A B) (a : A) : B :=
  @Identity.rec Type A (fun T _ => T) a B eq

/-! ## Definitional equalities -/

mltt def defeq_el_code {A : Type} (a : A) : A :=
  (fun (α : Type) (x : α) => x) ((fun (α : Type 1) (x : α) => x) Type A) a

/-! ## Using previous definitions -/

mltt def tm_refl' : tp_id := tm_refl

/-! ## Adding axioms -/

mltt axiom B : Type

mltt axiom b : B

mltt axiom C : B → Type

mltt axiom c : C b

/-! ## Using axioms -/

mltt def Cb : Type := C b

mltt noncomputable def c' : Cb := c

/-! ## Using `sorry` -/

/-- warning: declaration uses `sorry` -/
#guard_msgs in
mltt def foo : Type := sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs in
mltt def foo_hi : Type 4 := sorry

/-! ## Universe polymorphism (`#143`) -/

mltt def poly_id.{u} (A : Type u) (a : A) : A := a

-- Verify genuine external schematic type with no `Constraints u` parameter.
noncomputable section
example : (u : Nat) → SynthLean.CheckedDef (SynthLean.Axioms.empty Lean.Name (u + 1)) := poly_id

mltt def poly_const.{u, v} (A : Type u) (B : Type v) (a : A) (_ : B) : A := a

example : (u v : Nat) →
    SynthLean.CheckedDef (SynthLean.Axioms.empty Lean.Name (max (u + 1) (v + 1))) :=
  poly_const
end

mltt def poly_id_0 : Type 0 → Type 0 := poly_id.{1} (Type 0)
mltt def poly_id_hi : Type 4 → Type 4 := poly_id.{5} (Type 4)
mltt def tm_hi : Type 5 := Type 4

mltt def poly_use_poly.{u} (A : Type u) (a : A) : A :=
  poly_id.{u} A a

-- Verify `Expr.univMax` boundary values.
example : (SynthLean.Expr.univ (χ := Lean.Name) 0).univMax = 1 := rfl
example : (SynthLean.Expr.univ (χ := Lean.Name) 2).univMax = 3 := rfl
example : (SynthLean.Expr.univ (χ := Lean.Name) 3).univMax = 4 := rfl
example : (SynthLean.Expr.univ (χ := Lean.Name) 5).univMax = 6 := rfl

-- Verify `sorry` inside a universe-polymorphic definition.
/-- warning: declaration uses `sorry` -/
#guard_msgs in
mltt def poly_sorry.{u} (A : Type u) : A := sorry

-- Verify `sorry` at two distinct symbolic levels inside one definition.
/-- warning: declaration uses `sorry` -/
#guard_msgs in
mltt def poly_sorry_pair.{u, v} (A : Type u) (B : Type v) : (_ : A) × B := ⟨sorry, sorry⟩

-- Verify `Type (max u v)` handling in `predNatExpr` and `checkTm (.code _)`.
mltt def pflip.{u, v} (A : Type u) (B : Type v) (C : Type (max u v))
    (f : A → B → C) (b : B) (a : A) : C := f a b

mltt def poly_eta.{u, v} (A : Type u) (B : A → Type v) (f : (a : A) → B a) :
    Identity f (fun a => f a) := Identity.rfl

/-- warning: declaration uses `sorry` -/
#guard_msgs in
mltt def poly_sorry_max.{u, v} (A : Type (max u v)) : A := sorry

mltt def pmax_tp.{u, v} (A : Type u) (B : Type v) : Type (max u v + 1) :=
  (C : Type (max u v)) → A → B → C

-- Verify polymorphic `Identity.trans` and `Identity.symm` under default heartbeats.
mltt noncomputable def poly_id_trans.{u} (A : Type u) (a b c : A)
    (p : Identity a b) (q : Identity b c) : Identity a c := Identity.trans p q

mltt noncomputable def poly_id_symm_trans.{u} (A : Type u) (a b : A)
    (p : Identity a b) : Identity a a := Identity.trans p (Identity.symm p)

-- Verify user-defined universe-polymorphic axioms and overlapping/dependent instantiations.
mltt axiom myax.{u, v} : (A : Type u) → (B : Type v) → A

mltt noncomputable def use_myax_same.{u} (A : Type u) : (_ : A) × A :=
  ⟨myax.{u, u} A A, myax.{u, u} A A⟩

mltt noncomputable def use_myax.{u, v} (A : Type u) (B : Type v) : (_ : A) × B :=
  ⟨myax.{u, v} A B, myax.{v, u} B A⟩

mltt noncomputable def use_myax_overlap.{u, v} (A : Type u) (B : Type v) : (_ : A) × A :=
  ⟨myax.{u, v} A B, myax.{u, u} A A⟩

mltt axiom fam.{u, v} : (A : Type u) → (B : Type v) → A

mltt noncomputable def use_fam_succ.{u} (A : Type u) (B : Type (u + 1)) : (_ : A) × B :=
  ⟨fam.{u, u + 1} A B, fam.{u + 1, u} B A⟩

mltt axiom base_ax.{u} : (A : Type u) → Type u

mltt axiom dep_ax.{u} : (A : Type u) → base_ax.{u} A → A

mltt noncomputable def use_dep_ax.{u} (A : Type u) (x : base_ax.{u} A) : A :=
  dep_ax.{u} A x

mltt noncomputable def use_dep_ax_2.{u, v} (A : Type u) (B : Type v)
    (x : base_ax.{u} A) (y : base_ax.{v} B) : (_ : A) × B :=
  ⟨dep_ax.{u} A x, dep_ax.{v} B y⟩

/-- warning: declaration uses `sorry` -/
#guard_msgs in
mltt noncomputable def poly_fam_sorry.{u, v} (A : Type u) (B : Type v) : (_ : A) × B :=
  ⟨fam.{u, v} A B, sorry⟩

-- Verify 3+ overlapping instantiations, mixed sorry/Identity.trans, and non-fvar equalities.
mltt noncomputable def use_all3.{u, v} (A : Type u) (B : Type v) :
    (_ : A) × (_ : B) × A :=
  ⟨myax.{u, v} A B, myax.{v, u} B A, myax.{u, u} A A⟩

mltt axiom a1.{u} : (A : Type u) → A

mltt axiom a2.{u, v} : (A : Type u) → (B : Type v) → A

mltt noncomputable def use_all4.{u, v} (A : Type u) (B : Type v) :
    (_ : A) × (_ : B) × (_ : A) × B :=
  ⟨a2.{u, v} A B, a2.{v, u} B A, a2.{u, u} A A, a2.{v, v} B B⟩

/-- warning: declaration uses `sorry` -/
#guard_msgs in
mltt noncomputable def mix_all.{u, v} (A : Type u) (B : Type v) (a : A) :
    (_ : A) × (_ : A) × Identity a a :=
  ⟨myax.{u, v} A B, myax.{u, u} A A,
    Identity.trans (sorry : Identity a a) (sorry : Identity a a)⟩

mltt noncomputable def use_a1_max.{u, v} (A : Type (max u v)) (B : Type u) (C : Type v) :
    (_ : A) × (_ : B) × C :=
  ⟨a1.{max u v} A, a1.{u} B, a1.{v} C⟩

mltt noncomputable def use_a1_max_rev.{u, v} (A : Type v) (B : Type (max u v)) (C : Type u) :
    (_ : A) × (_ : B) × C :=
  ⟨a1.{v} A, a1.{max u v} B, a1.{u} C⟩

mltt noncomputable def use_a2_comm.{u, v} (A : Type u) (B : Type (max u v)) (C : Type (max v u)) :
    (_ : A) × A :=
  ⟨a2.{u, max u v} A B, a2.{u, max v u} A C⟩

-- Verify 6-variable assoc/comm `max` and multi-level `Identity.trans`/`symm` under default
-- `maxHeartbeats` without unfolding `Nat.max`.
mltt noncomputable def use_a1_6var.{u, v, w, x, y, z}
    (A : Type (max (max (max (max (max u v) w) x) y) z))
    (B : Type (max z (max y (max x (max w (max v u)))))) : (_ : A) × B :=
  ⟨a1.{max (max (max (max (max u v) w) x) y) z} A,
   a1.{max z (max y (max x (max w (max v u))))} B⟩

/-- warning: declaration uses `sorry` -/
#guard_msgs in
mltt noncomputable def id_trans_symm_multi.{u, v, w}
    (A : Type u) (a b : A) (B : Type (max v w)) (c d : B) :
    (_ : Identity a a) × Identity c c :=
  ⟨Identity.trans (sorry : Identity a b) (Identity.symm (sorry : Identity a b)),
   Identity.trans (sorry : Identity c d) (sorry : Identity d c)⟩

mltt noncomputable def use_dep_6var.{u, v, w, x, y, z}
    (A : Type (max (max (max (max (max u v) w) x) y) z))
    (B : Type (max z (max y (max x (max w (max v u))))))
    (p : base_ax.{max (max (max (max (max u v) w) x) y) z} A)
    (q : base_ax.{max z (max y (max x (max w (max v u))))} B) :
    (_ : A) × B :=
  ⟨dep_ax.{max (max (max (max (max u v) w) x) y) z} A p,
   dep_ax.{max z (max y (max x (max w (max v u))))} B q⟩

mltt noncomputable def use_myax_overlap6.{u, v, w, x, y, z}
    (A : Type (max (max u w) y))
    (B : Type (max (max v x) z)) : (_ : A) × A :=
  ⟨myax.{max (max u w) y, max (max v x) z} A B,
   myax.{max (max u w) y, max (max u w) y} A A⟩

-- Regression test for `cancelNatEqHyp` (`Nat.add_right_cancel` argument order).
mltt noncomputable def trigger_add_right_cancel.{u, v}
    (A : Type (u + 1)) (B : Type (v + 1)) : (_ : A) × B :=
  ⟨a1.{u + 1} A, a1.{v + 1} B⟩
