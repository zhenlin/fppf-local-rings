module

public import Mathlib
import FppfLocal.PicardTrivial

/-!
# The goal statement: an AIC local ring that is not fppf-local

This file states Theorem A of the proof outline in `README.md`.
The statements use only Mathlib definitions,
so they can be read without the rest of the development.
The proof imports the rest of the project privately; its one deep input is Grothendieck's theorem
(Stacks, Tag 0F2I) as formalised in Axiom Math's Stacks library.

A ring is *AIC* (absolutely integrally closed) if every monic polynomial of positive degree has a
root.
A local ring is *fppf-local* if every faithfully flat, finitely presented algebra over it has an
algebra map back to it.
Every fppf-local ring is AIC; Theorem A shows that the converse fails.

* `FppfLocal.exists_aic_free_rank_three_no_section` is Theorem A itself.
  The algebra `B` in it is free of rank three, the least rank at which the converse can fail.
* `FppfLocal.exists_aic_not_fppfLocal` restates it in terms of faithfully flat, finitely presented
  algebras, so that it visibly contradicts the definition of fppf-local rings.

In the proof, `B` is the cubic algebra `R(f)` of the binary cubic form
`a x³ + b x² y + c x y² + d y³` for suitable elements `a, b, c, d` of the maximal ideal of `A`.
-/

@[expose] public section

universe u

open Polynomial

namespace FppfLocal

/-- **Theorem A.**
Let `F` be a countable field.
There is a local `F`-algebra `A` in which every monic polynomial of positive degree has a root,
together with a commutative `A`-algebra `B`, free of rank three as an `A`-module, that has no
`A`-algebra map `B → A`. -/
theorem exists_aic_free_rank_three_no_section (F : Type u) [Field F] [Countable F] :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra F A),
      IsLocalRing A ∧
      (∀ p : A[X], p.Monic → 0 < p.natDegree → ∃ x : A, p.IsRoot x) ∧
      ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B),
        Nonempty (Module.Basis (Fin 3) A B) ∧ IsEmpty (B →ₐ[A] A) :=
  exists_aic_free_rank_three_no_section_of_trivialPicard F (admissibleTrivialPicard F)

/-- **Theorem A, fppf form.**
There is a local ring `A` in which every monic polynomial of positive degree has a root, but which
is not fppf-local: some faithfully flat, finitely presented `A`-algebra has no `A`-algebra map back
to `A`. -/
theorem exists_aic_not_fppfLocal :
    ∃ (A : Type) (_ : CommRing A),
      IsLocalRing A ∧
      (∀ p : A[X], p.Monic → 0 < p.natDegree → ∃ x : A, p.IsRoot x) ∧
      ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B),
        Module.FaithfullyFlat A B ∧ Algebra.FinitePresentation A B ∧ IsEmpty (B →ₐ[A] A) := by
  obtain ⟨A, _, _, hA, hroot, B, _, _, ⟨b⟩, hB⟩ := exists_aic_free_rank_three_no_section ℚ
  have := hA
  have : Module.Free A B := .of_basis b
  have : Module.Finite A B := .of_basis b
  have : Nontrivial B := b.repr.toEquiv.nontrivial
  have : Module.FinitePresentation A B := Module.finitePresentation_of_projective A B
  exact ⟨A, inferInstance, hA, hroot, B, inferInstance, inferInstance, inferInstance,
    inferInstance, hB⟩

end FppfLocal
