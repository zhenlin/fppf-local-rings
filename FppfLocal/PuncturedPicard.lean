module

public import FppfLocal.RankOne

/-!
# The Picard input in Čech form

A line bundle is trivial if its transition functions can be removed by rescaling its local
generators by units. This file uses this formulation on covers by distinguished opens of a
prime spectrum. It constructs and trivialises the cocycle of a matrix of rank one, and then
descends the resulting coefficients along the restriction map from the base ring.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open IsLocalRing PrimeSpectrum

namespace FppfLocal

universe u v

noncomputable section

variable {B : Type u} [CommRing B]

/-- The open complement of the closed point of a local spectrum. -/
def puncturedSpectrum (B : Type u) [CommRing B] [IsLocalRing B] : Opens (PrimeSpectrum B) :=
  ⟨{p | p.asIdeal ≠ maximalIdeal B}, by
    have hclosed := isClosed_zeroLocus (R := B) (maximalIdeal B : Set B)
    convert hclosed.isOpen_compl using 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, mem_zeroLocus]
    exact not_congr ⟨fun h ↦ h.ge,
      fun h ↦ ((maximalIdeal.isMaximal B).eq_of_le p.isPrime.ne_top h).symm⟩⟩

/-- Sections of the structure sheaf on an open of an affine spectrum. -/
abbrev Sections (U : Opens (PrimeSpectrum B)) :=
  (Spec.structureSheaf B).obj.obj (op U)

/-- Restriction of regular functions to a smaller open. -/
abbrev restrictSections {U V : Opens (PrimeSpectrum B)} (h : V ≤ U) :
    Sections U →+* Sections V :=
  ((Spec.structureSheaf B).obj.map (homOfLE h).op).hom

@[simp]
lemma restrictSections_restrictSections {U V W : Opens (PrimeSpectrum B)}
    (h : V ≤ U) (g : W ≤ V) (a : Sections U) :
    restrictSections g (restrictSections h a) = restrictSections (g.trans h) a := by
  change (Spec.structureSheaf B).obj.map (homOfLE g).op
      ((Spec.structureSheaf B).obj.map (homOfLE h).op a) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

@[simp]
lemma restrictSections_algebraMap {U V : Opens (PrimeSpectrum B)} (h : V ≤ U) (a : B) :
    restrictSections h (algebraMap B (Sections U) a) = algebraMap B (Sections V) a := rfl

/-- Triviality of the Picard group, expressed using unit cocycles on distinguished covers.
On the common open of three charts the transition from the first to the third is the product
of the transitions through the second. -/
def TrivialPicardOn (U : Opens (PrimeSpectrum B)) : Prop :=
  ∀ {ι : Type v} (f : ι → B), (⨆ i, basicOpen (f i)) = U →
    ∀ (t : ∀ i j, Sections (basicOpen (f i) ⊓ basicOpen (f j))),
      (∀ i j, IsUnit (t i j)) →
      (∀ i j k,
        restrictSections (inf_le_left : (basicOpen (f i) ⊓ basicOpen (f j)) ⊓
          basicOpen (f k) ≤ _) (t i j) *
        restrictSections (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (t j k) =
        restrictSections (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (t i k)) →
      ∃ s : ∀ i, Sections (basicOpen (f i)), (∀ i, IsUnit (s i)) ∧
        ∀ i j, t i j * restrictSections inf_le_right (s j) =
          restrictSections inf_le_left (s i)

private lemma exists_sections_gluing {ι : Type v} {U : Opens (PrimeSpectrum B)}
    (V : ι → Opens (PrimeSpectrum B)) (hV : (⨆ i, V i) = U)
    (s : ∀ i, Sections (V i))
    (hs : ∀ i j, restrictSections inf_le_left (s i) = restrictSections inf_le_right (s j)) :
    ∃ a : Sections U, ∀ i, restrictSections ((le_iSup V i).trans hV.le) a = s i := by
  obtain ⟨a, ha, -⟩ := (Spec.structureSheaf B).existsUnique_gluing' V U
    (fun i ↦ homOfLE ((le_iSup V i).trans hV.le)) hV.ge s hs
  exact ⟨a, ha⟩

private lemma sections_ext {ι : Type v} {U : Opens (PrimeSpectrum B)}
    (V : ι → Opens (PrimeSpectrum B)) (hV : (⨆ i, V i) = U)
    {a b : Sections U}
    (h : ∀ i, restrictSections ((le_iSup V i).trans hV.le) a =
      restrictSections ((le_iSup V i).trans hV.le) b) : a = b :=
  (Spec.structureSheaf B).eq_of_locally_eq' V U
    (fun i ↦ homOfLE ((le_iSup V i).trans hV.le)) hV.ge a b h

private lemma cancel_unit_right {R : Type*} [CommRing R] {a b c : R}
    (hc : IsUnit c) (h : a * c = b * c) : a = b := by
  obtain ⟨c', hc'⟩ := isUnit_iff_exists_inv.mp hc
  calc
    a = (a * c) * c' := by rw [mul_assoc, hc', mul_one]
    _ = (b * c) * c' := by rw [h]
    _ = b := by rw [mul_assoc, hc', mul_one]

private lemma exists_row_scale {R : Type*} [CommRing R] {I J : Type*}
    (M : Matrix I J R)
    (hM : ∀ i i' j j', M i j * M i' j' = M i j' * M i' j)
    (i j : I) (k : J) (hk : IsUnit (M i k)) :
    ∃ t : R, ∀ l, t * M i l = M j l := by
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp hk
  refine ⟨M j k * z, fun l ↦ cancel_unit_right hk ?_⟩
  calc
    (M j k * z * M i l) * M i k = M j k * M i l := by
      have hzi : z * M i k = 1 := by rwa [mul_comm]
      calc
        _ = (M j k * M i l) * (z * M i k) := by ac_rfl
        _ = _ := by rw [hzi, mul_one]
    _ = M j l * M i k := hM j i k l

/-- The factorisation on an open covered by the distinguished opens of the entries.
The Picard hypothesis supplies a common generator of the rows. -/
theorem rankOneFactorisation_on_open {I J : Type v}
    (M : Matrix I J B) {U : Opens (PrimeSpectrum B)}
    (hcover : (⨆ a : I × J, basicOpen (M a.1 a.2)) = U)
    (hPic : TrivialPicardOn.{u, v} U)
    (hM : ∀ i j k l, M i k * M j l = M i l * M j k) :
    ∃ (v : I → Sections U) (w : J → Sections U),
      ∀ i j, algebraMap B (Sections U) (M i j) = v i * w j := by
  classical
  let V (a : I × J) := basicOpen (M a.1 a.2)
  let row (W : Opens (PrimeSpectrum B)) : Matrix I J (Sections W) :=
    fun i j ↦ algebraMap B (Sections W) (M i j)
  have hres {W W' : Opens (PrimeSpectrum B)} (h : W' ≤ W) (i : I) (j : J) :
      restrictSections h (row W i j) = row W' i j := rfl
  have pivot (a : I × J) {W : Opens (PrimeSpectrum B)} (h : W ≤ V a) :
      IsUnit (row W a.1 a.2) := by
    have hp : IsUnit (row (V a) a.1 a.2) :=
      IsLocalization.map_units (Sections (V a)) (⟨M a.1 a.2, ⟨1, pow_one _⟩⟩ :
        Submonoid.powers (M a.1 a.2))
    exact hp.map (restrictSections h)
  have scale (a : I × J) {W : Opens (PrimeSpectrum B)} (h : W ≤ V a) (i : I) :
      ∃ t : Sections W, ∀ j, t * row W a.1 j = row W i j :=
    exists_row_scale (row W) (fun i i' j j' ↦ by
      simpa only [row, map_mul] using
        congrArg (algebraMap B (Sections W)) (hM i i' j j')) a.1 i a.2 (pivot a h)
  choose t ht using fun a b : I × J ↦
    scale a (W := V a ⊓ V b) inf_le_left b.1
  have htInv (a b : I × J) : IsUnit (t a b) := by
    obtain ⟨t', ht'⟩ := scale b (W := V a ⊓ V b) inf_le_right a.1
    refine isUnit_iff_exists_inv.mpr ⟨t', cancel_unit_right
      (pivot a (W := V a ⊓ V b) inf_le_left) ?_⟩
    rw [one_mul, mul_comm (t a b) t', mul_assoc, ht, ht']
  have cocycle (a b c : I × J) :
      restrictSections (inf_le_left : (V a ⊓ V b) ⊓ V c ≤ _) (t a b) *
        restrictSections (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (t b c) =
        restrictSections (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (t a c) := by
    let W := (V a ⊓ V b) ⊓ V c
    have trans_on {i j : I × J} (h : W ≤ V i ⊓ V j) (l : J) :
        restrictSections h (t i j) * row W i.1 l = row W j.1 l := by
      simpa only [map_mul, hres] using congrArg (restrictSections h) (ht i j l)
    apply cancel_unit_right (pivot a (W := W) (inf_le_left.trans inf_le_left))
    rw [mul_comm (restrictSections inf_le_left (t a b)), mul_assoc, trans_on, trans_on, trans_on]
  obtain ⟨s, hs, hsab⟩ := hPic (fun a : I × J ↦ M a.1 a.2) hcover t htInv cocycle
  let wLoc (a : I × J) (j : J) : Sections (V a) := s a * row (V a) a.1 j
  have hwLoc (j : J) (a b : I × J) :
      restrictSections inf_le_left (wLoc a j) = restrictSections inf_le_right (wLoc b j) := by
    simp only [wLoc, map_mul, hres]
    rw [← hsab a b, mul_comm (t a b), mul_assoc, ht]
  choose w hw using fun j ↦ exists_sections_gluing V hcover (fun a ↦ wLoc a j) (hwLoc j)
  have pivot_w (a : I × J) : IsUnit (wLoc a a.2) := (hs a).mul (pivot a le_rfl)
  have vLoc_exists (a : I × J) (i : I) :
      ∃ t : Sections (V a), ∀ j, t * wLoc a j = row (V a) i j := by
    obtain ⟨q, hq⟩ := scale a le_rfl i
    obtain ⟨s', hs'⟩ := isUnit_iff_exists_inv.mp (hs a)
    refine ⟨q * s', fun j ↦ ?_⟩
    have hss : s' * s a = 1 := by rwa [mul_comm]
    rw [show wLoc a j = s a * row (V a) a.1 j from rfl, ← mul_assoc, mul_assoc q, hss,
      mul_one, hq]
  choose vLoc hvLoc using vLoc_exists
  have hvCompat (i : I) (a b : I × J) :
      restrictSections inf_le_left (vLoc a i) = restrictSections inf_le_right (vLoc b i) := by
    apply cancel_unit_right ((pivot_w a).map
      (restrictSections (inf_le_left : V a ⊓ V b ≤ V a)))
    rw [← map_mul, hvLoc, hres, hwLoc, ← map_mul, hvLoc, hres]
  choose v hv using fun i ↦ exists_sections_gluing V hcover (fun a ↦ vLoc a i) (hvCompat i)
  refine ⟨v, w, fun i j ↦ sections_ext V hcover fun a ↦ ?_⟩
  rw [map_mul, hv, hw, hvLoc, restrictSections_algebraMap]

/-- Factorisation over the base ring, given trivial Čech Picard group and the Hartogs map. -/
theorem rankOneMatrix_factors_of_trivialPicard [IsLocalRing B] {I J : Type v}
    (M : Matrix I J B)
    (hM : ∀ i j k l, M i k * M j l = M i l * M j k)
    (hMax : ∀ P : Ideal B, P.IsPrime → (∀ i j, M i j ∈ P) → P.IsMaximal)
    (hPic : TrivialPicardOn.{u, v} (puncturedSpectrum B))
    (hΓ : Function.Bijective (algebraMap B (Sections (puncturedSpectrum B)))) :
    ∃ (a : I → B) (b : J → B), ∀ i j, M i j = a i * b j := by
  classical
  by_cases hm : ∀ i j, M i j ∈ maximalIdeal B
  · have hcover :
        (⨆ a : I × J, basicOpen (M a.1 a.2)) = puncturedSpectrum B := by
      apply SetLike.ext
      intro p
      rw [Opens.mem_iSup]
      simp only [mem_basicOpen]
      change (∃ a : I × J, M a.1 a.2 ∉ p.asIdeal) ↔ p.asIdeal ≠ maximalIdeal B
      constructor
      · rintro ⟨a, ha⟩ hp
        exact ha (hp.symm ▸ hm a.1 a.2)
      · intro hp
        by_contra! hall
        exact hp (eq_maximalIdeal (hMax _ p.isPrime fun i j ↦ hall (i, j)))
    obtain ⟨v, w, h⟩ := rankOneFactorisation_on_open M hcover hPic hM
    choose x hx using fun i ↦ hΓ.surjective (v i)
    choose y hy using fun j ↦ hΓ.surjective (w j)
    refine ⟨x, y, fun i j ↦ hΓ.injective ?_⟩
    rw [map_mul, hx, hy, h]
  · push Not at hm
    obtain ⟨i, j, hij⟩ := hm
    have hu : IsUnit (M i j) := Classical.not_not.mp (show ¬¬ IsUnit (M i j) from hij)
    choose v hv using fun k ↦ exists_row_scale M hM i k j hu
    exact ⟨v, M i, fun k l ↦ (hv k l).symm⟩

/-- The factorisation property used in the rank-three obstruction. -/
theorem rankOneFactorisation_of_trivialPicard [IsLocalRing B]
    (hPic : TrivialPicardOn.{u, 0} (puncturedSpectrum B))
    (hΓ : Function.Bijective (algebraMap B (Sections (puncturedSpectrum B)))) :
    RankOneFactorisation B :=
  fun M hM hMax ↦ rankOneMatrix_factors_of_trivialPicard M hM hMax hPic hΓ

end

end FppfLocal
