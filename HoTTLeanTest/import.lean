import HoTTLeanTest.basic

/-! Test importing a theory. -/

mltt noncomputable def tm_refl'' : tp_id := tm_refl'

mltt def B'' : Type := B

mltt def poly_id_imported : Type 4 → Type 4 := poly_id.{5} (Type 4)
mltt def rfl_imported.{u} (A : Type u) (a : A) : Identity a a := @Identity.rfl.{u} A a
