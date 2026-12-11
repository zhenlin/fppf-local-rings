module

public import FppfLocal.Admissible
public import FppfLocal.Base
public import StacksFrontier.RingTheory.LocalCompleteIntersection.FlatAscent
public import StacksFrontier.RingTheory.Different.Formula.SquarePresentation
public import StacksFrontier.RingTheory.Syntomic.RelativeGlobalCompleteIntersection
public import StacksFrontier.AlgebraicGeometry.PuncturedSpectrumPicard.CompleteIntersectionPicardTrivial

/-!
# Admissible rings are complete intersections

Lemma 3.1 of the proof outline in `README.md` uses that every admissible ring is a
complete intersection of dimension `4`, so that Grothendieck's theorem (Stacks, Tag 0F2I)
applies.
This file proves it with Axiom Math's Stacks library.

* `A[X]/(g)` with `g` monic is syntomic over `A`: it is finite, hence quasi-finite, and has a
  presentation with one variable and one relation (Stacks, Tag 00SW).
* Syntomic algebras over local complete intersection rings, and their localisations, are local
  complete intersection rings, and `O` is a localisation of a regular ring.
* The maximal ideal of an admissible ring has height at least `4` (Lemma 3.1).
-/

@[expose] public section

open Polynomial IsLocalRing LocalCompleteIntersection

namespace FppfLocal

universe u

/-- `A[X]/(g)` is syntomic over `A` when `g` is monic.

The proof is adapted from `Deformation.syntomic_quotient_X_sq` in Axiom Math's Stacks library
(github.com/AxiomMath/Stacks, `StacksFrontier/Deformation/FlatAlgebraLiftHenselizationRelative/
ForwardImplication.lean`), generalised from `X ^ 2` to a monic `g`. That library is licensed under
the Apache License 2.0, which therefore also applies to this proof; see `README.md`. -/
theorem syntomic_adjoinRoot {A : Type u} [CommRing A] {g : A[X]} (hg : g.Monic) :
    Algebra.Syntomic A (AdjoinRoot g) := by
  have hfin : Module.Finite A (A[X] ⧸ Ideal.span {g}) := hg.finite_quotient
  let e : MvPolynomial (Fin 1) A ≃ₐ[A] A[X] := MvPolynomial.uniqueAlgEquiv A (Fin 1)
  have : Algebra.IsRelativeGlobalCompleteIntersection A (A[X] ⧸ Ideal.span {g}) :=
    Algebra.IsRelativeGlobalCompleteIntersection.of_card_eq
      ((Algebra.Presentation.naive (v := fun _ : Fin 1 ↦ e.symm g)).ofAlgEquiv
        (Ideal.quotientEquivAlg _ (Ideal.span {g}) e
          (by rw [Ideal.map_span]; simp [Set.range_const]))) rfl
  exact Algebra.Syntomic.of_isRelativeGlobalCompleteIntersection A (A[X] ⧸ Ideal.span {g})

/-- Admissible algebras over a local complete intersection ring are local complete
intersection rings. -/
theorem IsAdmissible.isLocalCompleteIntersectionRing {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (hR : IsLocalCompleteIntersectionRing R)
    {B : Type u} [CommRing B] [Algebra R B] (h : IsAdmissible R B) :
    ∀ _ : IsNoetherianRing B, IsLocalCompleteIntersectionRing B := by
  induction h with
  | base => exact fun _ ↦ hR
  | @step B _ _ hB g hg N _ ih =>
    intro _
    have hNB := hB.isNoetherianRing
    have := syntomic_adjoinRoot hg
    have : IsNoetherianRing (AdjoinRoot g) := Algebra.FiniteType.isNoetherianRing B _
    have h1 : IsLocalCompleteIntersectionRing (AdjoinRoot g) :=
      isLocalCompleteIntersectionRing_of_syntomic B (AdjoinRoot g) (ih hNB)
    exact isLocalCompleteIntersectionRing_of_isLocalization h1 N.primeCompl
      (Localization.AtPrime N)

variable (F : Type u) [Field F]

/-- The base ring `O` is a local complete intersection ring. -/
theorem baseRing_isLocalCompleteIntersectionRing :
    IsLocalCompleteIntersectionRing (BaseRing F) :=
  isLocalCompleteIntersectionRing_of_isLocalization
    (isLocalCompleteIntersectionRing_of_isRegularRing (MvPolynomial (Fin 4) F))
    (originIdeal F).primeCompl (BaseRing F)

variable {F}

/-- Admissible rings are complete intersections. -/
theorem IsAdmissible.isCompleteIntersectionRing {B : Type u} [CommRing B]
    [Algebra (BaseRing F) B] (h : IsAdmissible (BaseRing F) B) :
    letI := h.isNoetherianRing
    letI := h.isLocalRing
    IsCompleteIntersectionRing B :=
  letI := h.isNoetherianRing
  letI := h.isLocalRing
  isCompleteIntersectionRing_of_isLocalCompleteIntersectionRing B
    (h.isLocalCompleteIntersectionRing (baseRing_isLocalCompleteIntersectionRing F) _)

/-- Admissible rings have dimension at least `4`. -/
theorem IsAdmissible.four_le_ringKrullDim {B : Type u} [CommRing B]
    [Algebra (BaseRing F) B] (h : IsAdmissible (BaseRing F) B) : 4 ≤ ringKrullDim B := by
  let := h.isLocalRing
  rw [← maximalIdeal_height_eq_ringKrullDim]
  exact WithBot.coe_le_coe.mpr ((four_le_height_maximalIdeal F).trans h.height_le)

/-- **Grothendieck's theorem on admissible rings.** The Picard group of the punctured spectrum
of an admissible ring is trivial (Stacks, Tag 0F2I, as formalised by Axiom Math). -/
theorem IsAdmissible.subsingleton_picardGroup {B : Type u} [CommRing B]
    [Algebra (BaseRing F) B] (h : IsAdmissible (BaseRing F) B) :
    letI := h.isLocalRing
    Subsingleton (Stacks.Divisors.puncturedSpectrum B).toScheme.picardGroup :=
  letI := h.isNoetherianRing
  letI := h.isLocalRing
  Stacks.PuncturedSpectrumPicard.subsingleton_picardGroup_puncturedSpectrum_of_completeIntersection
    B h.isCompleteIntersectionRing h.four_le_ringKrullDim

end FppfLocal
