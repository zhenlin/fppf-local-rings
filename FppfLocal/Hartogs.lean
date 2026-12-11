module

public import Mathlib.AlgebraicGeometry.StructureSheaf
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Tactic.Ring

/-!
# Sections over an open containing the basic opens of a regular pair

A section on such an open is uniquely determined on the first basic open.
Writing its restrictions with denominators that are powers of the two regular elements
shows that the first denominator divides its numerator.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite PrimeSpectrum TopologicalSpace
open RingTheory.Sequence
open scoped Pointwise

namespace FppfLocal

variable {B : Type*} [CommRing B]

private abbrev Sections (U : Opens (PrimeSpectrum.Top B)) :=
  (structureSheafInType B B).obj.obj (op U)

private def restrict {U V : Opens (PrimeSpectrum.Top B)} (h : V ≤ U) :
    Sections U →+* Sections V :=
  ((structurePresheafInCommRingCat B).map (homOfLE h).op).hom

@[simp] private lemma restrict_algebraMap {U V : Opens (PrimeSpectrum.Top B)} (h : V ≤ U)
    (r : B) : restrict h (algebraMap B (Sections U) r) = algebraMap B (Sections V) r := rfl

private lemma basicOpen_algebraMap_injective {x : B} (hx : IsSMulRegular B x) :
    Function.Injective (algebraMap B (Sections (basicOpen x))) := by
  intro a b hab
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq x hab
  exact hx.pow n (by simpa [smul_eq_mul] using hn)

private lemma basicOpen_mul_restrict_injective (f : B) {x : B} (hx : IsSMulRegular B x) :
    Function.Injective (restrict (show (basicOpen (f * x)) ≤ basicOpen f by
      rw [basicOpen_mul]; exact inf_le_left)) := by
  let F := Sections (basicOpen f)
  let G := Sections (basicOpen (f * x))
  let ρ : F →+* G := restrict (show (basicOpen (f * x)) ≤ basicOpen f by
    rw [basicOpen_mul]; exact inf_le_left)
  intro s t hst
  change ρ s = ρ t at hst
  have hρ (r : B) : ρ (algebraMap B F r) = algebraMap B G r := rfl
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj f s
  obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj f t
  have hcrossG : algebraMap B G (a * f ^ m) = algebraMap B G (b * f ^ n) := by
    have ha' := congrArg ρ ha
    have hb' := congrArg ρ hb
    change ρ (s * algebraMap B F f ^ n) = ρ (algebraMap B F a) at ha'
    change ρ (t * algebraMap B F f ^ m) = ρ (algebraMap B F b) at hb'
    simp only [map_mul, map_pow, hρ] at ha' hb'
    simp only [map_mul, map_pow]
    rw [← ha', ← hb', hst]
    ring
  obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (f * x) hcrossG
  have hk' : f ^ k * (a * f ^ m) = f ^ k * (b * f ^ n) := by
    apply hx.pow k
    simp only [smul_eq_mul]
    rw [mul_pow] at hk
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hk
  have hcrossF : algebraMap B F (a * f ^ m) = algebraMap B F (b * f ^ n) := by
    apply (IsLocalization.eq_iff_exists (Submonoid.powers f) F).2
    exact ⟨⟨f ^ k, k, rfl⟩, hk'⟩
  have hf : IsUnit (algebraMap B F f ^ (n + m)) :=
    (IsLocalization.Away.algebraMap_isUnit (S := F) f).pow _
  apply hf.mul_left_cancel
  calc
    (algebraMap B F f ^ (n + m)) * s = (algebraMap B F a) * (algebraMap B F f ^ m) := by
      rw [mul_comm _ s, pow_add, ← mul_assoc, ha]
    _ = (algebraMap B F b) * (algebraMap B F f ^ n) := by
      simpa only [map_mul, map_pow] using hcrossF
    _ = (algebraMap B F f ^ (n + m)) * t := by
      rw [← hb, mul_assoc, ← pow_add, add_comm m n, mul_comm]

/-- The basic open of a non-zero-divisor detects equality of sections on a larger open. -/
private lemma basicOpen_restrict_injective {U : Opens (PrimeSpectrum.Top B)} {x : B}
    (hx : IsSMulRegular B x) (hxU : basicOpen x ≤ U) :
    Function.Injective (restrict hxU) := by
  intro s t hst
  refine Subtype.ext (funext fun p ↦ ?_)
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hpf, hfU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open p.property U.is_open'
  have h₁ : basicOpen (f * x) ≤ basicOpen f := by rw [basicOpen_mul]; exact inf_le_left
  have h₂ : basicOpen (f * x) ≤ basicOpen x := by rw [basicOpen_mul]; exact inf_le_right
  have hres : restrict (show basicOpen f ≤ U from hfU) s = restrict hfU t :=
    basicOpen_mul_restrict_injective f hx (congrArg (restrict h₂) hst)
  exact congrArg (fun z : Sections (basicOpen f) ↦ z.val ⟨p.val, hpf⟩) hres

/-- The second element of a regular pair is regular modulo every power of the first. -/
private lemma pow_dvd_of_dvd_mul {x y : B} (hx : IsSMulRegular B x)
    (hy : ∀ z : B, x ∣ y * z → x ∣ z) (n m : ℕ) (a : B)
    (ha : x ^ n ∣ y ^ m * a) : x ^ n ∣ a := by
  have hy' (m : ℕ) : ∀ z : B, x ∣ y ^ m * z → x ∣ z := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro z hz
      rw [pow_succ', mul_assoc] at hz
      exact ih z (hy _ hz)
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have hxa : x ∣ a := hy' m a ((dvd_pow_self x (Nat.succ_ne_zero _)).trans ha)
    obtain ⟨a', rfl⟩ := hxa
    obtain ⟨b, hb⟩ := ha
    have hab : y ^ m * a' = x ^ n * b := by
      apply hx
      simpa [smul_eq_mul, pow_succ', mul_assoc, mul_left_comm] using hb
    obtain ⟨c, hc⟩ := ih a' ⟨b, hab⟩
    exact ⟨c, by rw [hc, pow_succ', mul_assoc]⟩

/-- Any open containing the principal opens of a regular pair has no new global functions. -/
theorem hartogs_bijective {U : Opens (PrimeSpectrum.Top B)} {x y : B}
    (hxU : basicOpen x ≤ U) (hyU : basicOpen y ≤ U)
    (hreg : IsWeaklyRegular B [x, y]) :
    Function.Bijective (algebraMap B ((structureSheafInType B B).obj.obj (op U))) := by
  change Function.Bijective (algebraMap B (Sections U))
  obtain ⟨hx, hy⟩ := (isWeaklyRegular_cons_iff B x [y]).mp hreg
  rw [isWeaklyRegular_singleton_iff] at hy
  have hy' (z : B) (hz : x ∣ y * z) : x ∣ z := by
    have hmem : y • z ∈ x • (⊤ : Submodule B B) := by
      obtain ⟨r, hr⟩ := hz
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨r, Submodule.mem_top, hr.symm⟩
    obtain ⟨r, -, hr⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1
      (mem_of_isSMulRegular_quotient_of_smul_mem hy hmem)
    exact ⟨r, hr.symm⟩
  refine ⟨fun a b hab ↦ basicOpen_algebraMap_injective hx (congrArg (restrict hxU) hab), ?_⟩
  intro s
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj x (restrict hxU s)
  obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj y (restrict hyU s)
  have haU : s * algebraMap B (Sections U) x ^ n = algebraMap B (Sections U) a := by
    apply basicOpen_restrict_injective hx hxU
    simpa using ha
  have haY := congrArg (restrict hyU) haU
  simp only [map_mul, map_pow, restrict_algebraMap] at haY
  have heqY : algebraMap B (Sections (basicOpen y)) (y ^ m * a) =
      algebraMap B (Sections (basicOpen y)) (x ^ n * b) := by
    simp only [map_mul, map_pow]
    rw [← haY, ← hb]
    ring
  obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq y heqY
  have hdiv : x ^ n ∣ y ^ (k + m) * a := by
    use y ^ k * b
    simpa [pow_add, mul_assoc, mul_left_comm] using hk
  obtain ⟨a', ha'⟩ := pow_dvd_of_dvd_mul hx hy' n (k + m) a hdiv
  refine ⟨a', basicOpen_restrict_injective hx hxU ?_⟩
  simp only [restrict_algebraMap]
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := Sections (basicOpen x)) x).pow n
  apply hu.mul_left_cancel
  rw [← map_pow, ← map_mul, ← ha', ← ha, map_pow, mul_comm]

end FppfLocal
