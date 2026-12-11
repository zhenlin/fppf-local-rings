module

public import FppfLocal.PuncturedPicard
public import FppfLocal.AdmissibleHartogs
public import FppfLocal.Conditional

/-!
# Theorem A, conditional on the punctured Picard input

The first two base parameters give a regular pair at every admissible stage.
Hartogs' lemma and the Čech Picard hypothesis now imply the rank-one factorisation
property used by `FppfLocal.Conditional`.
-/

@[expose] public section

open IsLocalRing PrimeSpectrum RingTheory.Sequence Polynomial

namespace FppfLocal

universe u

variable {B : Type u} [CommRing B] [IsLocalRing B]

lemma basicOpen_le_puncturedSpectrum {x : B} (hx : x ∈ maximalIdeal B) :
    basicOpen x ≤ puncturedSpectrum B := by
  intro p hp
  change p.asIdeal ≠ maximalIdeal B
  intro heq
  exact (mem_basicOpen _ _).mp hp (heq.symm ▸ hx)

/-- Lemma 2.1 when two elements of the maximal ideal form a weakly regular sequence. -/
theorem rankOneFactorisation_of_trivialPicard_of_regularPair
    (hPic : TrivialPicardOn.{u, 0} (puncturedSpectrum B))
    {x y : B} (hx : x ∈ maximalIdeal B) (hy : y ∈ maximalIdeal B)
    (hreg : IsWeaklyRegular B [x, y]) : RankOneFactorisation B := by
  apply rankOneFactorisation_of_trivialPicard hPic
  exact hartogs_bijective (basicOpen_le_puncturedSpectrum hx)
    (basicOpen_le_puncturedSpectrum hy) hreg

/-- On the punctured spectrum of a noetherian local ring of depth at least two,
every regular function comes from a unique element of the ring. -/
theorem puncturedSections_bijective_of_depth [IsNoetherianRing B]
    (hdepth : 2 ≤ IsLocalRing.depth (ModuleCat.of B B)) :
    Function.Bijective (algebraMap B (Sections (puncturedSpectrum B))) := by
  by_contra h
  have hle : IsLocalRing.depth (ModuleCat.of B B) ≤ 1 := by
    rw [IsLocalRing.depth_eq_sSup_length_isRegular]
    apply sSup_le
    rintro _ ⟨rs, hreg, hmem, rfl⟩
    rcases rs with _ | ⟨x, _ | ⟨y, rs⟩⟩
    · simp
    · simp
    · exfalso
      apply h
      exact hartogs_bijective
        (basicOpen_le_puncturedSpectrum (hmem x (by simp)))
        (basicOpen_le_puncturedSpectrum (hmem y (by simp)))
        ((isWeaklyRegular_append_iff B [x, y] rs).mp hreg.toIsWeaklyRegular).1
  exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (hdepth.trans hle)

/-- Lemma 2.1 for the rank-three obstruction, with the depth hypothesis of the outline. -/
theorem rankOneFactorisation_of_trivialPicard_of_depth [IsNoetherianRing B]
    (hPic : TrivialPicardOn.{u, 0} (puncturedSpectrum B))
    (hdepth : 2 ≤ IsLocalRing.depth (ModuleCat.of B B)) :
    RankOneFactorisation B :=
  rankOneFactorisation_of_trivialPicard hPic (puncturedSections_bijective_of_depth hdepth)

/-- The Picard input needed for Theorem A, on the admissible stages of the construction. -/
def AdmissibleTrivialPicard (F : Type u) [Field F] : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra (BaseRing F) A]
    (hA : IsAdmissible (BaseRing F) A),
    letI := hA.isLocalRing
    TrivialPicardOn.{u, 0} (puncturedSpectrum A)

/-- Theorem A under the single Čech Picard hypothesis on admissible rings. -/
theorem exists_aic_free_rank_three_no_section_of_trivialPicard
    (F : Type u) [Field F] [Countable F] (hPic : AdmissibleTrivialPicard F) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra F A),
      IsLocalRing A ∧
      (∀ p : A[X], p.Monic → 0 < p.natDegree → ∃ x : A, p.IsRoot x) ∧
      ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C),
        Nonempty (Module.Basis (Fin 3) A C) ∧ IsEmpty (C →ₐ[A] A) := by
  apply exists_aic_free_rank_three_no_section_of_rankOneFactorisation F
  intro A _ _ hA
  let := hA.isLocalRing
  let := hA.isLocalHom
  have hm (i : Fin 4) : algebraMap (BaseRing F) A (param F i) ∈ maximalIdeal A :=
    (map_mem_nonunits_iff (algebraMap (BaseRing F) A) _).2 (param_mem_maximalIdeal F i)
  exact rankOneFactorisation_of_trivialPicard_of_regularPair (hPic A hA) (hm 0) (hm 1)
    (hA.param_weaklyRegular F)

/-- The fppf form of Theorem A under the Čech Picard input over the rational numbers. -/
theorem exists_aic_not_fppfLocal_of_trivialPicard (hPic : AdmissibleTrivialPicard ℚ) :
    ∃ (A : Type) (_ : CommRing A),
      IsLocalRing A ∧
      (∀ p : A[X], p.Monic → 0 < p.natDegree → ∃ x : A, p.IsRoot x) ∧
      ∃ (C : Type) (_ : CommRing C) (_ : Algebra A C),
        Module.FaithfullyFlat A C ∧ Algebra.FinitePresentation A C ∧ IsEmpty (C →ₐ[A] A) := by
  obtain ⟨A, _, _, hA, hroot, C, _, _, ⟨b⟩, hC⟩ :=
    exists_aic_free_rank_three_no_section_of_trivialPicard ℚ hPic
  have := hA
  have : Module.Free A C := .of_basis b
  have : Module.Finite A C := .of_basis b
  have : Nontrivial C := b.repr.toEquiv.nontrivial
  have : Module.FinitePresentation A C := Module.finitePresentation_of_projective A C
  exact ⟨A, inferInstance, hA, hroot, C, inferInstance, inferInstance, inferInstance,
    inferInstance, hC⟩

end FppfLocal
