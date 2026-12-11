module

public import FppfLocal.CubicRing
public import FppfLocal.RankOne
public import FppfLocal.Base
public import FppfLocal.Admissible
public import FppfLocal.Construction

/-!
# Theorem A, conditional on the rank-one factorisation property

This file assembles the proof of Theorem A of the proof outline in `README.md` from §§1–3,
with one hypothesis: every admissible ring over `O = F[a, b, c, d]_(a, b, c, d)` has the
rank-one factorisation property `FppfLocal.RankOneFactorisation`.
In the outline, that property comes from Lemma 2.1, Lemma 3.1 and Grothendieck's theorem
(Stacks, Tag 0F2I); they are formalised in later files and used in `FppfLocal.Statement`.
-/

@[expose] public section

universe u

open Polynomial IsLocalRing

namespace FppfLocal

variable (F : Type u) [Field F]

/-- The retraction equations (4.1) over `O`, as polynomials in `λ = X 0` and `μ = X 1`. -/
noncomputable def retractionPolys : Fin 3 → MvPolynomial (Fin 2) (BaseRing F) :=
  let a := param F 0; let b := param F 1; let c := param F 2; let d := param F 3
  let X := MvPolynomial.X (R := BaseRing F) (σ := Fin 2)
  let C := MvPolynomial.C (R := BaseRing F) (σ := Fin 2)
  ![X 0 * X 1 + C (a * d),
    X 0 * X 0 + C (a * c) - C b * X 0 + C a * X 1,
    X 1 * X 1 + C (b * d) - C d * X 0 + C c * X 1]

lemma aeval_retractionPolys {B : Type*} [CommRing B] [Algebra (BaseRing F) B] (y : Fin 2 → B) :
    (∀ i, MvPolynomial.aeval y (retractionPolys F i) = 0) ↔
      RetractionEquations (algebraMap _ B (param F 0)) (algebraMap _ B (param F 1))
        (algebraMap _ B (param F 2)) (algebraMap _ B (param F 3)) (y 0) (y 1) := by
  simp only [Fin.forall_fin_succ, retractionPolys, RetractionEquations]
  simp only [Fin.isValue, Matrix.cons_val_zero, map_add, map_mul, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, Matrix.cons_val_succ, map_sub, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.succ_zero_eq_one, IsEmpty.forall_iff, and_true]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

/-- Over an admissible ring, (4.1) has no solution, given the rank-one factorisation property:
Proposition 2.3 with Lemma 3.1. -/
lemma not_retractionEquations_of_isAdmissible {B : Type u} [CommRing B]
    [Algebra (BaseRing F) B] (hB : IsAdmissible (BaseRing F) B) (hRF : RankOneFactorisation B)
    (l m : B) :
    ¬ RetractionEquations (algebraMap _ B (param F 0)) (algebraMap _ B (param F 1))
      (algebraMap _ B (param F 2)) (algebraMap _ B (param F 3)) l m := by
  intro h
  have := hB.isLocalRing
  have := hB.isNoetherianRing
  have := hB.isLocalHom
  have hmem : ∀ i, algebraMap _ B (param F i) ∈ maximalIdeal B := fun i ↦
    (map_mem_nonunits_iff (algebraMap (BaseRing F) B) _).2 (param_mem_maximalIdeal F i)
  refine no_retraction_of_rankOneFactorisation (hmem 0) (hmem 1) (hmem 2) (hmem 3) ?_ ?_ hRF
    l m h
  · intro P hP h0 h1 h2 h3
    have hc : (P.comap (algebraMap (BaseRing F) B)).IsMaximal := by
      refine isMaximal_of_param_mem F _ fun i ↦ ?_
      fin_cases i <;> assumption
    refine hB.isMaximal_of_map_le P (Ideal.map_le_iff_le_comap.2 ?_)
    exact (hc.eq_of_le (maximalIdeal.isMaximal _).ne_top (le_maximalIdeal hc.ne_top)).ge
  · exact (four_le_height_maximalIdeal F).trans hB.height_le

/-- **Theorem A, conditional on the rank-one factorisation property** of admissible rings. -/
theorem exists_aic_free_rank_three_no_section_of_rankOneFactorisation [Countable F]
    (hRF : ∀ (B : Type u) [CommRing B] [Algebra (BaseRing F) B],
      IsAdmissible (BaseRing F) B → RankOneFactorisation B) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra F A),
      IsLocalRing A ∧
      (∀ p : A[X], p.Monic → 0 < p.natDegree → ∃ x : A, p.IsRoot x) ∧
      ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B),
        Nonempty (Module.Basis (Fin 3) A B) ∧ IsEmpty (B →ₐ[A] A) := by
  obtain ⟨A, _, _, hA, haic, htrans⟩ := exists_aic_colimit (BaseRing F)
    (fun B _ _ ↦ IsAdmissible (BaseRing F) B) .base (fun _ _ _ h ↦ h.isLocalRing)
    (fun _ _ _ h ↦ h.countable) fun _ _ _ h g hg hd ↦ h.exists_root g hg hd
  let : Algebra F A := ((algebraMap (BaseRing F) A).comp (algebraMap F (BaseRing F))).toAlgebra
  let e : Fin 4 → A := fun i ↦ algebraMap (BaseRing F) A (param F i)
  refine ⟨A, inferInstance, inferInstance, hA, haic, CubicRing (e 0) (e 1) (e 2) (e 3),
    inferInstance, inferInstance, ⟨CubicRing.basis⟩, ⟨fun φ ↦ ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := CubicRing.retraction_equations φ
  obtain ⟨B, _, _, hB, y, hy⟩ := htrans (Fin 2) (Fin 3) (retractionPolys F)
    ![φ CubicRing.ω, φ CubicRing.θ] ((aeval_retractionPolys F _).2 ⟨h1, h2, h3⟩)
  exact not_retractionEquations_of_isAdmissible F hB (hRF B hB) (y 0) (y 1)
    ((aeval_retractionPolys F y).1 hy)

end FppfLocal
