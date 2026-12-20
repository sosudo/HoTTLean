---
layout: default
---

# HoTTLean: Semantics of HoTT in Lean

**HoTTLean** is a Lean (`v4.34.1`) formalization of the groupoid model of homotopy type theory
and of category-theoretic models of Martin-Löf type theories via **π-clans**, together with a
certifying proof mode for developing synthetic mathematics inside those type theories.

## Components

- **Deep embedding of MLTT syntax** (`HoTTLean.Syntax`) with Π, Σ, Id types, base constants, and
  external universe polymorphism.
- **SynthLean** (`HoTTLean.Frontend`), a proof assistant for deeply embedded theories backed by a
  certifying NbE typechecker (`HoTTLean.Typechecker`).
- **Structured π-clan semantics** (`HoTTLean.Model.Structured`, `HoTTLean.Model.Unstructured`)
  and soundness of interpretation (`ofType_ofTerm_sound`).
- **`sorry`-free groupoid π-clan model** (`HoTTLean.Groupoids`,
  `HoTTLean.Groupoids.StructuredModel`) with Π, Σ, and Id types.
- **Examples** (`HoTTLeanTest/`): `unitt` (interpreting a unit type into `GroupoidModel.liftSeq`)
  and `hott0` (proving the structure identity principle for set-magmas from `funext₀₀` and
  `setUv₀₀`).

## Links

- [Blueprint (web)](blueprint/)
- [Blueprint (PDF)](blueprint.pdf)
- [Dependency graph](blueprint/dep_graph_document.html)
- [Lean API documentation](docs/)
- [GitHub repository (`sosudo/HoTTLean`)](https://github.com/sosudo/HoTTLean)
- [Lean Zulip](https://leanprover.zulipchat.com/)

## Papers

- Joseph Hua and Yiming Xu, [Polynomial Functors in π-clans for the Semantics of Type Theory](https://arxiv.org/abs/2602.05689) (`arXiv:2602.05689`)
- Wojciech Nawrocki, [A Certifying Proof Assistant for Synthetic Mathematics in Lean](https://voidma.in/assets/papers/2026nawrocki_certifying_proof_assistant_synthetic_mathematics_lean.pdf) (2026)
- [Path Types in Algebraic Type Theory](https://arxiv.org/abs/2601.06567v1) (`arXiv:2601.06567v1`)
