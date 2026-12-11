module

public import Mathlib

/-!
# Admissible rings (§3 of the outline)

Let `R` be a noetherian local ring.
An `R`-algebra is *admissible* if it is obtained from `R` by finitely many steps of the form
`B ↦ (B[X]/(g))_𝔑`, with `g` monic and `𝔑` a maximal ideal.

For admissible `B` we prove the parts of Lemma 3.1 that do not involve complete intersections:

* `B` is noetherian and local, and `R → B` is a local homomorphism;
* every prime of `B` containing `𝔪_R B` is maximal;
* `ht 𝔪_B ≥ ht 𝔪_R`, by going down for the flat map `R → B`;
* `B` is countable if `R` is.

`IsAdmissible.exists_root` is Lemma 3.2: a monic polynomial over an admissible ring acquires a
root in an admissible extension, along a local homomorphism.

That admissible rings are complete intersections (the rest of Lemma 3.1) is proved in
`FppfLocal.CompleteIntersection`.
-/

@[expose] public section

universe u

open Polynomial IsLocalRing

namespace FppfLocal

variable (R : Type u) [CommRing R]

/-- Admissible `R`-algebras: `R` itself, and `(B[X]/(g))_𝔑` for admissible `B`, monic `g` and a
maximal ideal `𝔑` of `B[X]/(g)`. -/
inductive IsAdmissible : (B : Type u) → [CommRing B] → [Algebra R B] → Prop
  | base : IsAdmissible R
  | step {B : Type u} [CommRing B] [Algebra R B] (hB : IsAdmissible B) (g : B[X])
      (hg : g.Monic) (N : Ideal (AdjoinRoot g)) [N.IsMaximal] :
      IsAdmissible (Localization.AtPrime N)

/-! ### One step `B ↦ (B[X]/(g))_𝔑` -/

section Step

variable {B : Type u} [CommRing B] (g : B[X]) (hg : g.Monic)
variable (N : Ideal (AdjoinRoot g)) [N.IsMaximal]

include hg in
lemma step_free : Module.Free B (AdjoinRoot g) := .of_basis (AdjoinRoot.powerBasis' hg).basis

include hg in
lemma step_finite : Module.Finite B (AdjoinRoot g) := .of_basis (AdjoinRoot.powerBasis' hg).basis

include hg in
lemma step_isIntegral : Algebra.IsIntegral B (AdjoinRoot g) := by
  have := step_finite g hg
  infer_instance

include hg in
lemma step_flat : Module.Flat B (Localization.AtPrime N) := by
  have := step_free g hg
  infer_instance

include hg in
/-- `𝔑` lies over the maximal ideal of `B`, since `B[X]/(g)` is integral over `B`. -/
lemma step_comap [IsLocalRing B] :
    N.comap (algebraMap B (AdjoinRoot g)) = maximalIdeal B := by
  have := step_isIntegral g hg
  exact IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal N)

lemma comap_maximalIdeal_step :
    (maximalIdeal (Localization.AtPrime N)).comap
      (algebraMap (AdjoinRoot g) (Localization.AtPrime N)) = N :=
  Localization.AtPrime.under_maximalIdeal

include hg in
lemma step_comap_maximalIdeal [IsLocalRing B] :
    (maximalIdeal (Localization.AtPrime N)).comap (algebraMap B (Localization.AtPrime N)) =
      maximalIdeal B := by
  rw [IsScalarTower.algebraMap_eq B (AdjoinRoot g) (Localization.AtPrime N), ← Ideal.comap_comap,
    comap_maximalIdeal_step, step_comap g hg]

include hg in
lemma step_isLocalHom [IsLocalRing B] :
    IsLocalHom (algebraMap B (Localization.AtPrime N)) :=
  ((local_hom_tfae _).out 5 1).mp (step_comap_maximalIdeal g hg N)

include hg in
/-- A prime of `(B[X]/(g))_𝔑` lying over the maximal ideal of `B` is maximal. -/
lemma step_isMaximal [IsLocalRing B] (Q : Ideal (Localization.AtPrime N)) [hQ : Q.IsPrime]
    (hQB : Q.comap (algebraMap B (Localization.AtPrime N)) = maximalIdeal B) : Q.IsMaximal := by
  have := step_isIntegral g hg
  set Q' := Q.comap (algebraMap (AdjoinRoot g) (Localization.AtPrime N))
  have hQ'N : Q' ≤ N := by
    rw [← comap_maximalIdeal_step g N]
    exact Ideal.comap_mono (le_maximalIdeal hQ.ne_top)
  have hQ'max : Q'.IsMaximal := by
    refine Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := B) Q' ?_
    rw [Ideal.under, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq, hQB]
    exact maximalIdeal.isMaximal B
  have hQ'eq : Q' = N := hQ'max.eq_of_le (Ideal.IsMaximal.ne_top inferInstance) hQ'N
  have hle : maximalIdeal (Localization.AtPrime N) ≤ Q := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_le_iff_le_comap.2 hQ'eq.ge
  rw [← (maximalIdeal.isMaximal _).eq_of_le hQ.ne_top hle]
  exact maximalIdeal.isMaximal _

include hg in
lemma step_height_le [IsNoetherianRing B] [IsLocalRing B] :
    (maximalIdeal B).height ≤ (maximalIdeal (Localization.AtPrime N)).height := by
  have := step_flat g hg N
  have : (maximalIdeal (Localization.AtPrime N)).LiesOver (maximalIdeal B) :=
    ⟨(step_comap_maximalIdeal g hg N).symm⟩
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal B)
    (maximalIdeal (Localization.AtPrime N))]
  exact le_self_add

instance countable_polynomial [Countable B] : Countable B[X] :=
  inferInstanceAs (Countable (AddMonoidAlgebra B ℕ))

lemma step_countable [Countable B] : Countable (Localization.AtPrime N) := by
  have : Countable (AdjoinRoot g) := (AdjoinRoot.mk_surjective (g := g)).countable
  exact (IsLocalization.mk'_surjective N.primeCompl).countable

end Step

variable {R} [IsNoetherianRing R] [IsLocalRing R]
variable {B : Type u} [CommRing B] [Algebra R B]

namespace IsAdmissible

/-- The invariants of admissible rings, proved together by induction. -/
theorem invariants (h : IsAdmissible R B) :
    IsNoetherianRing B ∧ ∃ _ : IsLocalRing B, IsLocalHom (algebraMap R B) ∧
      (∀ P : Ideal B, P.IsPrime → (maximalIdeal R).map (algebraMap R B) ≤ P → P.IsMaximal) ∧
      (maximalIdeal R).height ≤ (maximalIdeal B).height := by
  induction h with
  | base =>
    refine ⟨inferInstance, inferInstance, ?_, fun P hP hle ↦ ?_, le_rfl⟩
    · rw [Algebra.algebraMap_self]
      infer_instance
    · rw [Algebra.algebraMap_self, Ideal.map_id] at hle
      rw [← (maximalIdeal.isMaximal R).eq_of_le hP.ne_top hle]
      exact maximalIdeal.isMaximal R
  | @step B _ _ hB g hg N _ ih =>
    obtain ⟨_, _, _, hmax, hht⟩ := ih
    have := step_isLocalHom g hg N
    refine ⟨inferInstance, inferInstance, ?_, fun Q hQ hle ↦ ?_,
      hht.trans (step_height_le g hg N)⟩
    · rw [IsScalarTower.algebraMap_eq R B (Localization.AtPrime N)]
      exact RingHom.isLocalHom_comp _ _
    · refine step_isMaximal g hg N Q ?_
      refine IsLocalRing.eq_maximalIdeal (hmax _ inferInstance ?_)
      rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq,
        ← Ideal.map_le_iff_le_comap]
      exact hle

theorem isNoetherianRing (h : IsAdmissible R B) : IsNoetherianRing B := h.invariants.1

theorem isLocalRing (h : IsAdmissible R B) : IsLocalRing B := h.invariants.2.1

theorem isLocalHom (h : IsAdmissible R B) : IsLocalHom (algebraMap R B) := by
  obtain ⟨_, _, h, -⟩ := h.invariants
  exact h

theorem isMaximal_of_map_le (h : IsAdmissible R B) (P : Ideal B) [hP : P.IsPrime]
    (hle : (maximalIdeal R).map (algebraMap R B) ≤ P) : P.IsMaximal := by
  obtain ⟨_, _, -, h, -⟩ := h.invariants
  exact h P hP hle

theorem height_le (h : IsAdmissible R B) [IsLocalRing B] :
    (maximalIdeal R).height ≤ (maximalIdeal B).height := by
  obtain ⟨_, _, -, -, h⟩ := h.invariants
  exact h

omit [IsNoetherianRing R] [IsLocalRing R] in
theorem countable [Countable R] (h : IsAdmissible R B) : Countable B := by
  induction h with
  | base => infer_instance
  | @step B _ _ hB g hg N _ ih => exact step_countable g N

/-- **Lemma 3.2.** A monic polynomial of positive degree over an admissible ring has a root in
an admissible extension, along a local homomorphism. -/
theorem exists_root (h : IsAdmissible R B) (g : B[X]) (hg : g.Monic) (hdeg : 0 < g.natDegree) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra R C) (φ : B →ₐ[R] C),
      IsAdmissible R C ∧ IsLocalHom (φ : B →+* C) ∧ ∃ x, (g.map (φ : B →+* C)).IsRoot x := by
  have := h.isLocalRing
  have : Nontrivial (AdjoinRoot g) := by
    have : Nonempty (Fin (AdjoinRoot.powerBasis' hg).dim) :=
      ⟨⟨0, by rwa [AdjoinRoot.powerBasis'_dim]⟩⟩
    exact (AdjoinRoot.powerBasis' hg).basis.repr.toEquiv.nontrivial
  obtain ⟨N, hN⟩ := Ideal.exists_maximal (AdjoinRoot g)
  refine ⟨Localization.AtPrime N, inferInstance, inferInstance,
    IsScalarTower.toAlgHom R B (Localization.AtPrime N), h.step g hg N, ?_,
    algebraMap (AdjoinRoot g) (Localization.AtPrime N) (AdjoinRoot.root g), ?_⟩
  · exact step_isLocalHom g hg N
  · rw [IsRoot, IsScalarTower.coe_toAlgHom,
      IsScalarTower.algebraMap_eq B (AdjoinRoot g) (Localization.AtPrime N), eval_map,
      ← hom_eval₂, AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root, map_zero]

end IsAdmissible

end FppfLocal
