module

public import Mathlib

/-!
# An absolutely integrally closed local ring that is not fppf-local

A commutative ring is *absolutely integrally closed* (AIC) if every monic polynomial of positive
degree over it has a root. A local ring `A` is *fppf-local* if every faithfully flat, finitely
presented `A`-algebra admits an `A`-algebra map back to `A`; these are the local rings classified
by the big fppf topos. Every fppf-local ring is AIC, since `A[T]/(g)` is free of rank `deg g` for
monic `g`. Wraith conjectured that the fppf topos classifies algebraically closed local rings
(*Generic Galois theory of local rings*, 1979, p. 743), and Schröer asked whether every AIC local
ring is fppf-local (*Points in the fppf topology*, 2017, p. 433). The statements below answer
Schröer's question negatively, and refute Wraith's conjecture when algebraic closedness is read as
every monic polynomial having a root.

These are the statements of `FppfLocal/Statement.lean`, elaborated with Mathlib alone and left as
`sorry`. `lake comparator` checks that the proofs in `FppfLocal.Statement` prove exactly these
statements, so nothing imported by the proof (the rest of the project and Axiom's Stacks library)
can change what the statements mean.
-/

@[expose] public section

universe u

open Polynomial

namespace FppfLocal

/-- For every countable field `F`, there are a local `F`-algebra `A` in which every monic polynomial
of positive degree has a root, and an `A`-algebra `B` that is free of rank three as an `A`-module,
such that there is no `A`-algebra homomorphism `B → A`. -/
theorem exists_aic_free_rank_three_no_section (F : Type u) [Field F] [Countable F] :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra F A),
      IsLocalRing A ∧
      (∀ p : A[X], p.Monic → 0 < p.natDegree → ∃ x : A, p.IsRoot x) ∧
      ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B),
        Nonempty (Module.Basis (Fin 3) A B) ∧ IsEmpty (B →ₐ[A] A) := by
  sorry

/-- There is an absolutely integrally closed local ring `A` that is not fppf-local: some faithfully
flat, finitely presented `A`-algebra `B` admits no `A`-algebra homomorphism `B → A`. -/
theorem exists_aic_not_fppfLocal :
    ∃ (A : Type) (_ : CommRing A),
      IsLocalRing A ∧
      (∀ p : A[X], p.Monic → 0 < p.natDegree → ∃ x : A, p.IsRoot x) ∧
      ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B),
        Module.FaithfullyFlat A B ∧ Algebra.FinitePresentation A B ∧ IsEmpty (B →ₐ[A] A) := by
  sorry

end FppfLocal
