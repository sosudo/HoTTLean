# Goal

Migrate HoTTLean to Lean v4.34.1.
Use the Poly fork at https://github.com/sosudo/Poly.
Use commit cc08a1f77c20e07a7366f0824ecd36ae472c0377.
This fork already uses Lean v4.34.1 and Mathlib v4.34.1.
Use its local checkdecls package. Do not restore the old Git requirement.
Use doc-gen4 v4.34.1 for the optional documentation configuration.

Preserve the mathematical statements and theory interfaces.
Do not add sorry terms or axioms. Keep the existing theory axioms.
Do not delete failed declarations or exclude them from the build.
Repair compiler failures in dependency order.
Use the Forum to share blockers and useful repairs.
Let Luna take small local repairs. Let Sol take routine Lean repairs.
Let Terra take complex repairs and the final review.
Do not repeat failed attempts without new compiler evidence.
Keep requests and tool output short to limit subscription use.

Check all default targets, all NaturalModel modules, and all test modules.
The final external checks are lake build, lake build NaturalModel, and lake test.
Do not try to import all modules into one environment.
NaturalModel and Unstructured export the same names.
Do not migrate the obsolete attic directory.
Write all new documentation in ASD-STE100.
Record each changed file, its reason, and its check result.

## State

The dependency URLs are prepared. No target build has passed yet.
