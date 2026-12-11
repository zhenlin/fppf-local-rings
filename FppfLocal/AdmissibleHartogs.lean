module

public import FppfLocal.Admissible
public import FppfLocal.Base
public import FppfLocal.Hartogs
import Mathlib.RingTheory.Regular.Flat

/-!
# Regular pairs on admissible rings

The first two coordinate variables are a regular pair over the polynomial ring at the origin.
Flatness of localisation and of the finite steps in a monic tower preserves this pair.
-/

@[expose] public section

open MvPolynomial IsLocalRing RingTheory.Sequence
open scoped Pointwise

namespace FppfLocal

universe u

/-- An admissible algebra is flat over its base. -/
theorem IsAdmissible.flat {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (h : IsAdmissible R B) : Module.Flat R B := by
  induction h with
  | base => infer_instance
  | @step B _ _ hB g hg N _ ih =>
    let := step_flat g hg N
    exact Module.Flat.trans R B (Localization.AtPrime N)

/-- The first two variables form a weak regular sequence in the polynomial ring. -/
private lemma variables_weaklyRegular (F : Type u) [Field F] :
    IsWeaklyRegular (MvPolynomial (Fin 4) F)
      [(X 0 : MvPolynomial (Fin 4) F), X 1] := by
  let P := MvPolynomial (Fin 4) F
  have hx : IsSMulRegular P (X 0 : P) := by
    intro a b hab
    exact mul_left_cancel₀ (X_ne_zero 0) hab
  apply (isWeaklyRegular_cons_iff P (X 0) [X 1]).2
  refine ⟨hx, (isWeaklyRegular_singleton_iff _ _).2 ?_⟩
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro w hw
  obtain ⟨r, -, hr⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hw
  have hdiv : (X 0 : P) ∣ X 1 * w := ⟨r, hr.symm⟩
  have hdiv' : (X 0 : P) ∣ w :=
    (X_dvd_mul_iff.mp hdiv).resolve_left (by simp [X_dvd_X])
  obtain ⟨s, hs⟩ := hdiv'
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨s, Submodule.mem_top, hs.symm⟩

/-- The images of the first two parameters are a weak regular sequence on every admissible stage. -/
theorem IsAdmissible.param_weaklyRegular (F : Type u) [Field F] {B : Type u} [CommRing B]
    [Algebra (BaseRing F) B] (h : IsAdmissible (BaseRing F) B) :
    IsWeaklyRegular B [algebraMap (BaseRing F) B (param F 0),
      algebraMap (BaseRing F) B (param F 1)] := by
  have hbase : IsWeaklyRegular (BaseRing F) [param F 0, param F 1] := by
    simpa only [List.map_cons, List.map_nil, param] using
      (variables_weaklyRegular F).of_isLocalization (BaseRing F) (originIdeal F).primeCompl
  let := h.flat
  simpa only [List.map_cons, List.map_nil] using hbase.of_flat (S := B)

end FppfLocal
