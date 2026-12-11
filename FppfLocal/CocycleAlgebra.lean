module

public import FppfLocal.PuncturedPicard

/-!
# Restriction identities for Čech unit cocycles on a spectrum

These are the identities needed to turn a cocycle in the sense of `FppfLocal.TrivialPicardOn`
into the gluing datum of Axiom Math's `Stacks.SheafOfModules.UnitTransitionCocycle`: the
cocycle identity on any open inside three charts, the triviality of `t i i`, and
`t i j * t j i = 1`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace FppfLocal

universe u v

variable {B : Type u} [CommRing B] {ι : Type v} (V : ι → Opens (PrimeSpectrum B))
  (t : ∀ i j, Sections (V i ⊓ V j))

/-- The cocycle identity of `FppfLocal.TrivialPicardOn`, for a general family of opens. -/
def IsCocycle : Prop :=
  ∀ i j k, restrictSections (inf_le_left : (V i ⊓ V j) ⊓ V k ≤ _) (t i j) *
    restrictSections (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (t j k) =
    restrictSections (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (t i k)

variable {V t}

/-- The cocycle identity on any open inside three charts. -/
lemma IsCocycle.on (h : IsCocycle V t) {Z : Opens (PrimeSpectrum B)} (i j k : ι)
    (hi : Z ≤ V i) (hj : Z ≤ V j) (hk : Z ≤ V k) :
    restrictSections (le_inf hi hj) (t i j) * restrictSections (le_inf hj hk) (t j k) =
      restrictSections (le_inf hi hk) (t i k) := by
  have e := congrArg (restrictSections (le_inf (le_inf hi hj) hk)) (h i j k)
  simpa only [map_mul, restrictSections_restrictSections] using e

/-- A unit cocycle is trivial on the diagonal. -/
lemma IsCocycle.self_eq_one (h : IsCocycle V t) (hunit : ∀ i j, IsUnit (t i j)) (i : ι) :
    t i i = 1 := by
  have e := h.on (Z := V i ⊓ V i) i i i inf_le_left inf_le_left inf_le_left
  have hid : ∀ a : Sections (V i ⊓ V i),
      restrictSections (le_inf (inf_le_left : V i ⊓ V i ≤ V i) inf_le_left) a = a := by
    intro a
    change (Spec.structureSheaf B).obj.map (homOfLE _).op a = a
    rw [show (homOfLE (le_inf (inf_le_left : V i ⊓ V i ≤ V i) inf_le_left)).op =
      𝟙 (op (V i ⊓ V i)) from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
    rfl
  rw [hid] at e
  exact (hunit i i).mul_left_cancel (e.trans (mul_one _).symm)

/-- On any open inside two charts, `t i j * t j i = 1`. -/
lemma IsCocycle.mul_swap (h : IsCocycle V t) (hunit : ∀ i j, IsUnit (t i j))
    {Z : Opens (PrimeSpectrum B)} (i j : ι) (hi : Z ≤ V i) (hj : Z ≤ V j) :
    restrictSections (le_inf hi hj) (t i j) * restrictSections (le_inf hj hi) (t j i) = 1 := by
  rw [h.on i j i hi hj hi, h.self_eq_one hunit i, map_one]

end FppfLocal
