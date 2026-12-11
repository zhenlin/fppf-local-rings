module

public import FppfLocal.CocycleAlgebra
public import FppfLocal.CompleteIntersection
public import FppfLocal.PicardConditional
public import StacksFrontier.AlgebraicGeometry.NormInvertible.Cocycle

/-!
# From the Picard group of the punctured spectrum to the Čech hypothesis

Let `P` be an open of `Spec B` whose Picard group, as a scheme, is trivial in the sense of
Axiom Math's Stacks library.
A unit cocycle `t` on a cover of `P` by distinguished opens `D(f i)` glues to an invertible
module on `P` (`Stacks.SheafOfModules.UnitTransitionCocycle.glue`).
That module is trivial, and the coordinates of the global section corresponding to `1`
are units `s i` with `t i j * s j = s i`.
So `FppfLocal.TrivialPicardOn P` holds.

With Grothendieck's theorem for admissible rings (`FppfLocal.IsAdmissible.subsingleton_picardGroup`)
this discharges the hypothesis `FppfLocal.AdmissibleTrivialPicard` of `FppfLocal.PicardConditional`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace PrimeSpectrum

namespace FppfLocal

universe u

variable {B : Type u} [CommRing B]

noncomputable section

variable (P : (Spec (.of B)).Opens)

lemma img_mono {W W' : P.toScheme.Opens} (h : W' ≤ W) : P.ι ''ᵁ W' ≤ P.ι ''ᵁ W :=
  (P.ι.opensFunctor.map (homOfLE h)).le

lemma img_le_of_le_preimage {W : P.toScheme.Opens} {D : Opens (PrimeSpectrum B)}
    (h : W ≤ P.ι ⁻¹ᵁ D) : P.ι ''ᵁ W ≤ D := by
  rintro x ⟨y, hy, rfl⟩
  exact h hy

lemma le_img_preimage {D : Opens (PrimeSpectrum B)} (h : D ≤ P) :
    D ≤ P.ι ''ᵁ (P.ι ⁻¹ᵁ D) := by
  intro x hx
  exact ⟨⟨x, h hx⟩, hx, rfl⟩

lemma presheaf_map_eq {W W' : P.toScheme.Opens} (h : W' ≤ W) (a : Γ(P.toScheme, W)) :
    P.toScheme.presheaf.map (homOfLE h).op a = restrictSections (img_mono P h) a := rfl

lemma restrictSections_self {U : Opens (PrimeSpectrum B)} (h : U ≤ U) (a : Sections U) :
    restrictSections h a = a := by
  change (Spec.structureSheaf B).obj.map (homOfLE h).op a = a
  rw [show (homOfLE h).op = 𝟙 (op U) from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
  rfl

variable {ι : Type u} (f : ι → B) (hf : (⨆ i, basicOpen (f i)) = P)
  (t : ∀ i j, Sections (basicOpen (f i) ⊓ basicOpen (f j))) (hunit : ∀ i j, IsUnit (t i j))
  (hcoc : IsCocycle (fun i ↦ basicOpen (f i)) t)

/-- The charts of the cover, as opens of the punctured spectrum. -/
abbrev chart (i : ι) : P.toScheme.Opens := P.ι ⁻¹ᵁ basicOpen (f i)

include hcoc in
/-- The gluing datum of a unit cocycle on a distinguished cover of `P`.
Axiom's convention: a section is a family `s i` with `u i j * s i = s j`, so `u i j` is `t j i`. -/
def unitCocycle : Stacks.SheafOfModules.UnitTransitionCocycle P.toScheme.toRingedSpace
    (chart P f) where
  transition i j W hi hj :=
    Units.map (restrictSections (le_inf (img_le_of_le_preimage P hj)
      (img_le_of_le_preimage P hi))).toMonoidHom (hunit j i).unit
  restrict {i j V W} hi hj h := by
    apply Units.ext
    exact restrictSections_restrictSections _ _ _
  symm i j W hi hj := by
    apply eq_inv_of_mul_eq_one_left
    apply Units.ext
    exact hcoc.mul_swap hunit i j (img_le_of_le_preimage P hi) (img_le_of_le_preimage P hj)
  cocycle i j k W hi hj hk := by
    apply Units.ext
    exact hcoc.on k j i (img_le_of_le_preimage P hk) (img_le_of_le_preimage P hj)
      (img_le_of_le_preimage P hi)

include hf in
lemma chart_cover : (⊤ : P.toScheme.Opens) ≤ ⨆ i, chart P f i := by
  intro x _
  have hx : x.val ∈ (⨆ i, basicOpen (f i)) := hf ▸ x.property
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  exact Opens.mem_iSup.mpr ⟨i, hi⟩

include hf hunit hcoc in
/-- **A unit cocycle on a distinguished cover of `P` is a coboundary** when the Picard group of
`P` is trivial. -/
theorem exists_unit_coboundary [Subsingleton P.toScheme.picardGroup] :
    ∃ s : ∀ i, Sections (basicOpen (f i)), (∀ i, IsUnit (s i)) ∧
      ∀ i j, t i j * restrictSections inf_le_right (s j) = restrictSections inf_le_left (s i) := by
  classical
  let D := unitCocycle P f t hunit hcoc
  have hU := chart_cover P f hf
  have hL := D.isInvertible_glue hU
  have h0 : P.toScheme.picardClass D.glue hL = 0 := Subsingleton.elim _ _
  obtain ⟨φ⟩ := (P.toScheme.picardClass_eq_zero_iff D.glue hL).mp h0
  -- The image of `1` over each open.
  let a : ∀ W : P.toScheme.Opens, D.sectionsSubmodule W := fun W ↦
    φ.inv.val.app (op W) (1 : Γ(P.toScheme, W))
  -- It is compatible with restriction.
  have ha : ∀ {W W' : P.toScheme.Opens} (h : W' ≤ W), D.sectionsMap h (a W) = a W' := by
    intro W W' h
    have e := congrArg (fun k ↦ k (1 : Γ(P.toScheme, W)))
      (congrArg ModuleCat.Hom.hom (φ.inv.val.naturality (homOfLE h).op))
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp] at e
    refine e.symm.trans ?_
    change φ.inv.val.app (op W') _ = φ.inv.val.app (op W') (1 : Γ(P.toScheme, W'))
    exact congrArg _ (map_one ((Spec (.of B)).presheaf.map
      (homOfLE (img_mono P h)).op).hom)
  -- The coordinates over the charts are units.
  have hc : ∀ i, IsUnit (D.chartLinearEquiv i (le_refl (chart P f i)) (a (chart P f i))) := by
    intro i
    let e1 := D.chartLinearEquiv i (le_refl (chart P f i))
    let b := e1.symm 1
    let r : Γ(P.toScheme, chart P f i) := φ.hom.val.app (op (chart P f i)) b
    have h1 : φ.inv.val.app (op (chart P f i)) r = b := by
      have := congrArg (fun k : D.glue ⟶ D.glue ↦ k.val.app (op (chart P f i)) b) φ.hom_inv_id
      exact this
    have h2 : φ.inv.val.app (op (chart P f i)) r = r • a (chart P f i) := by
      have := (φ.inv.val.app (op (chart P f i))).hom.map_smul r (1 : Γ(P.toScheme, chart P f i))
      exact (congrArg _ (mul_one r).symm).trans this
    have h3 : r * e1 (a (chart P f i)) = 1 := by
      rw [← smul_eq_mul, ← e1.map_smul, ← h2, h1, LinearEquiv.apply_symm_apply]
    exact IsUnit.of_mul_eq_one_right _ h3
  -- The coordinates of the global section, restricted to the distinguished opens.
  let g := a ⊤
  have hDP : ∀ i, basicOpen (f i) ≤ P := fun i ↦ hf ▸ le_iSup (fun i ↦ basicOpen (f i)) i
  have hDimg : ∀ i, basicOpen (f i) ≤ P.ι ''ᵁ (⊤ ⊓ chart P f i) := fun i ↦
    (le_img_preimage P (hDP i)).trans (img_mono P (le_inf le_top le_rfl))
  refine ⟨fun i ↦ restrictSections (hDimg i) (g.val i), fun i ↦ ?_, fun i j ↦ ?_⟩
  · have key : restrictSections (le_img_preimage P (hDP i))
        (D.chartLinearEquiv i (le_refl (chart P f i)) (a (chart P f i))) =
        restrictSections (hDimg i) (g.val i) := by
      rw [← ha (le_top : chart P f i ≤ ⊤)]
      change restrictSections _ (restrictSections _ ((D.sectionsMap _ g).val i)) = _
      rw [Stacks.SheafOfModules.UnitTransitionCocycle.sectionsMap_val]
      change restrictSections _ (restrictSections _ (restrictSections _ (g.val i))) = _
      exact (congrArg (restrictSections _) (restrictSections_restrictSections _ _ _)).trans
        (restrictSections_restrictSections _ _ _)
    exact cast (congrArg IsUnit key) ((hc i).map _)
  · have hZ : basicOpen (f i) ⊓ basicOpen (f j) ≤
        P.ι ''ᵁ ((⊤ ⊓ chart P f j) ⊓ (⊤ ⊓ chart P f i)) := by
      intro x hx
      exact ⟨⟨x, hDP i hx.1⟩, ⟨⟨trivial, hx.2⟩, ⟨trivial, hx.1⟩⟩, rfl⟩
    have e := congrArg (restrictSections hZ) (g.property j i)
    change restrictSections hZ (restrictSections _ (t i j) * restrictSections _ (g.val j)) =
      restrictSections hZ (restrictSections _ (g.val i)) at e
    refine (congrArg₂ (· * ·) ?_ ?_).trans ((map_mul _ _ _).symm.trans (e.trans ?_))
    · exact ((restrictSections_restrictSections _ _ _).trans (restrictSections_self _ _)).symm
    · exact (restrictSections_restrictSections _ _ _).trans
        (restrictSections_restrictSections _ _ _).symm
    · exact (restrictSections_restrictSections _ _ _).trans
        (restrictSections_restrictSections _ _ _).symm

end

variable (B) in
/-- Axiom's punctured spectrum is the punctured spectrum of `FppfLocal.puncturedSpectrum`. -/
lemma stacks_puncturedSpectrum_eq [IsLocalRing B] :
    (Stacks.Divisors.puncturedSpectrum B : Opens (PrimeSpectrum B)) = puncturedSpectrum B := by
  ext p
  change p ≠ IsLocalRing.closedPoint B ↔ p.asIdeal ≠ IsLocalRing.maximalIdeal B
  exact not_congr PrimeSpectrum.ext_iff

/-- Trivial Picard group of an open of `Spec B` gives the Čech hypothesis on it. -/
theorem trivialPicardOn_of_subsingleton (P : (Spec (.of B)).Opens)
    [Subsingleton P.toScheme.picardGroup] :
    TrivialPicardOn.{u, u} (P : Opens (PrimeSpectrum B)) :=
  fun f hf t hunit hcoc ↦ exists_unit_coboundary P f hf t hunit hcoc

/-- The Čech hypothesis for covers indexed in `Type u` implies it for covers indexed in `Type`. -/
theorem TrivialPicardOn.down {U : Opens (PrimeSpectrum B)} (h : TrivialPicardOn.{u, u} U) :
    TrivialPicardOn.{u, 0} U := by
  intro ι f hf t hunit hcoc
  obtain ⟨s, hs, hst⟩ := h (ι := ULift.{u} ι) (fun i ↦ f i.down)
    (by rw [← hf]; exact (Equiv.ulift.iSup_comp (g := fun i ↦ basicOpen (f i))))
    (fun i j ↦ t i.down j.down) (fun i j ↦ hunit _ _) (fun i j k ↦ hcoc _ _ _)
  exact ⟨fun i ↦ s ⟨i⟩, fun i ↦ hs _, fun i j ↦ hst _ _⟩

/-- **The hypothesis `FppfLocal.AdmissibleTrivialPicard` holds**: punctured spectra of admissible
rings have trivial Picard group in the Čech sense. -/
theorem admissibleTrivialPicard (F : Type u) [Field F] : AdmissibleTrivialPicard F := by
  intro A _ _ hA
  let := hA.isLocalRing
  have := hA.subsingleton_picardGroup
  have h : TrivialPicardOn.{u, u} _ :=
    @trivialPicardOn_of_subsingleton _ _ (Stacks.Divisors.puncturedSpectrum A) _
  rw [stacks_puncturedSpectrum_eq] at h
  exact @TrivialPicardOn.down _ _ _ h

end FppfLocal
