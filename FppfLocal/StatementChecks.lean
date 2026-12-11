module

public import Mathlib

/-!
# Sanity checks on the goal statement

These examples show that neither clause of `FppfLocal.exists_aic_free_rank_three_no_section` is
vacuous: the root condition holds for algebraically closed fields, and some algebra with a basis
indexed by `Fin 3` does have an algebra map back to the base.
-/

open Polynomial

/-- Algebraically closed fields satisfy the root condition of Theorem A. -/
example (K : Type) [Field K] [IsAlgClosed K] :
    ∀ p : K[X], p.Monic → 0 < p.natDegree → ∃ x : K, p.IsRoot x := fun p _ hp ↦
  IsAlgClosed.exists_root p (natDegree_pos_iff_degree_pos.mp hp).ne'

/-- Over any commutative ring, `A × A × A` is free of rank three and has an algebra map to `A`. -/
example (A : Type) [CommRing A] :
    Nonempty (Module.Basis (Fin 3) A (Fin 3 → A)) ∧ Nonempty ((Fin 3 → A) →ₐ[A] A) :=
  ⟨⟨Pi.basisFun A (Fin 3)⟩, ⟨Pi.evalAlgHom A (fun _ ↦ A) 0⟩⟩
