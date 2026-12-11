module

public import Mathlib

/-!
# The cubic algebra of a binary cubic form

For elements `a b c d` of a commutative ring `A`, the cubic algebra `R(f)` of the binary cubic
form `f = a x³ + b x² y + c x y² + d y³` is free over `A` on `1, ω, θ`, with multiplication
```
ω θ = -a d,    ω² = -a c + b ω - a θ,    θ² = -b d + d ω - c θ.
```
We realise it as the type `CubicRing a b c d` of triples `(x, y, z)`, standing for
`x + y ω + z θ`.

An `A`-algebra map `R(f) → A` sends `ω, θ` to a solution `(λ, μ)` of the retraction equations
(4.1) of the proof outline in `README.md`:
```
λ μ = -a d,    λ² = -a c + b λ - a μ,    μ² = -b d + d λ - c μ.
```
-/

@[expose] public section

universe u

namespace FppfLocal

variable {A : Type u} [CommRing A]

/-- The cubic algebra `R(f)` of `f = a x³ + b x² y + c x y² + d y³`: the element `⟨x, y, z⟩`
stands for `x + y ω + z θ`. -/
@[ext]
structure CubicRing (a b c d : A) where
  /-- The coefficient of `1`. -/
  x : A
  /-- The coefficient of `ω`. -/
  y : A
  /-- The coefficient of `θ`. -/
  z : A

namespace CubicRing

variable {a b c d : A}

instance : Zero (CubicRing a b c d) := ⟨⟨0, 0, 0⟩⟩
instance : One (CubicRing a b c d) := ⟨⟨1, 0, 0⟩⟩
instance : Add (CubicRing a b c d) := ⟨fun p q ↦ ⟨p.x + q.x, p.y + q.y, p.z + q.z⟩⟩
instance : Neg (CubicRing a b c d) := ⟨fun p ↦ ⟨-p.x, -p.y, -p.z⟩⟩
instance : Sub (CubicRing a b c d) := ⟨fun p q ↦ ⟨p.x - q.x, p.y - q.y, p.z - q.z⟩⟩
instance : SMul ℕ (CubicRing a b c d) := ⟨fun n p ↦ ⟨n • p.x, n • p.y, n • p.z⟩⟩
instance : SMul ℤ (CubicRing a b c d) := ⟨fun n p ↦ ⟨n • p.x, n • p.y, n • p.z⟩⟩
instance : NatCast (CubicRing a b c d) := ⟨fun n ↦ ⟨n, 0, 0⟩⟩
instance : IntCast (CubicRing a b c d) := ⟨fun n ↦ ⟨n, 0, 0⟩⟩

/-- Multiplication, from `ω θ = -a d`, `ω² = -a c + b ω - a θ` and `θ² = -b d + d ω - c θ`. -/
instance : Mul (CubicRing a b c d) :=
  ⟨fun p q ↦
    ⟨p.x * q.x - a * d * (p.y * q.z + p.z * q.y) - a * c * (p.y * q.y) - b * d * (p.z * q.z),
     p.x * q.y + p.y * q.x + b * (p.y * q.y) + d * (p.z * q.z),
     p.x * q.z + p.z * q.x - a * (p.y * q.y) - c * (p.z * q.z)⟩⟩

@[simp] lemma zero_x : (0 : CubicRing a b c d).x = 0 := rfl
@[simp] lemma zero_y : (0 : CubicRing a b c d).y = 0 := rfl
@[simp] lemma zero_z : (0 : CubicRing a b c d).z = 0 := rfl
@[simp] lemma one_x : (1 : CubicRing a b c d).x = 1 := rfl
@[simp] lemma one_y : (1 : CubicRing a b c d).y = 0 := rfl
@[simp] lemma one_z : (1 : CubicRing a b c d).z = 0 := rfl
@[simp] lemma add_x (p q : CubicRing a b c d) : (p + q).x = p.x + q.x := rfl
@[simp] lemma add_y (p q : CubicRing a b c d) : (p + q).y = p.y + q.y := rfl
@[simp] lemma add_z (p q : CubicRing a b c d) : (p + q).z = p.z + q.z := rfl
@[simp] lemma neg_x (p : CubicRing a b c d) : (-p).x = -p.x := rfl
@[simp] lemma neg_y (p : CubicRing a b c d) : (-p).y = -p.y := rfl
@[simp] lemma neg_z (p : CubicRing a b c d) : (-p).z = -p.z := rfl
@[simp] lemma sub_x (p q : CubicRing a b c d) : (p - q).x = p.x - q.x := rfl
@[simp] lemma sub_y (p q : CubicRing a b c d) : (p - q).y = p.y - q.y := rfl
@[simp] lemma sub_z (p q : CubicRing a b c d) : (p - q).z = p.z - q.z := rfl
@[simp] lemma nsmul_x (n : ℕ) (p : CubicRing a b c d) : (n • p).x = n • p.x := rfl
@[simp] lemma nsmul_y (n : ℕ) (p : CubicRing a b c d) : (n • p).y = n • p.y := rfl
@[simp] lemma nsmul_z (n : ℕ) (p : CubicRing a b c d) : (n • p).z = n • p.z := rfl
@[simp] lemma zsmul_x (n : ℤ) (p : CubicRing a b c d) : (n • p).x = n • p.x := rfl
@[simp] lemma zsmul_y (n : ℤ) (p : CubicRing a b c d) : (n • p).y = n • p.y := rfl
@[simp] lemma zsmul_z (n : ℤ) (p : CubicRing a b c d) : (n • p).z = n • p.z := rfl
@[simp] lemma natCast_x (n : ℕ) : (n : CubicRing a b c d).x = n := rfl
@[simp] lemma natCast_y (n : ℕ) : (n : CubicRing a b c d).y = 0 := rfl
@[simp] lemma natCast_z (n : ℕ) : (n : CubicRing a b c d).z = 0 := rfl
@[simp] lemma intCast_x (n : ℤ) : (n : CubicRing a b c d).x = n := rfl
@[simp] lemma intCast_y (n : ℤ) : (n : CubicRing a b c d).y = 0 := rfl
@[simp] lemma intCast_z (n : ℤ) : (n : CubicRing a b c d).z = 0 := rfl
@[simp] lemma mul_x (p q : CubicRing a b c d) :
    (p * q).x = p.x * q.x - a * d * (p.y * q.z + p.z * q.y) - a * c * (p.y * q.y) -
      b * d * (p.z * q.z) := rfl
@[simp] lemma mul_y (p q : CubicRing a b c d) :
    (p * q).y = p.x * q.y + p.y * q.x + b * (p.y * q.y) + d * (p.z * q.z) := rfl
@[simp] lemma mul_z (p q : CubicRing a b c d) :
    (p * q).z = p.x * q.z + p.z * q.x - a * (p.y * q.y) - c * (p.z * q.z) := rfl

instance : CommRing (CubicRing a b c d) where
  add_assoc _ _ _ := by ext <;> simp <;> ring
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp <;> ring
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  mul_comm _ _ := by ext <;> simp <;> ring
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  nsmul n p := n • p
  nsmul_zero _ := by ext <;> simp
  nsmul_succ _ _ := by ext <;> simp <;> ring
  zsmul n p := n • p
  zsmul_zero' _ := by ext <;> simp
  zsmul_succ' _ _ := by ext <;> simp <;> ring
  zsmul_neg' _ _ := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ _ := by ext <;> simp
  intCast_ofNat _ := by ext <;> simp
  intCast_negSucc _ := by ext <;> simp
  npow := npowRec

/-- `A` acts on `R(f)` through the coefficients. -/
instance : Algebra A (CubicRing a b c d) where
  smul r p := ⟨r * p.x, r * p.y, r * p.z⟩
  algebraMap :=
    { toFun r := ⟨r, 0, 0⟩
      map_one' := rfl
      map_mul' _ _ := by ext <;> simp
      map_zero' := rfl
      map_add' _ _ := by ext <;> simp }
  commutes' _ _ := by ext <;> simp <;> ring
  smul_def' _ _ := by ext <;> simp [HSMul.hSMul]

@[simp] lemma smul_x (r : A) (p : CubicRing a b c d) : (r • p).x = r * p.x := rfl
@[simp] lemma smul_y (r : A) (p : CubicRing a b c d) : (r • p).y = r * p.y := rfl
@[simp] lemma smul_z (r : A) (p : CubicRing a b c d) : (r • p).z = r * p.z := rfl

/-- `R(f)` is free on `1, ω, θ`. -/
noncomputable def basis : Module.Basis (Fin 3) A (CubicRing a b c d) :=
  Module.Basis.ofEquivFun
    { toFun p := ![p.x, p.y, p.z]
      invFun v := ⟨v 0, v 1, v 2⟩
      left_inv _ := rfl
      right_inv v := by ext i; fin_cases i <;> rfl
      map_add' _ _ := by ext i; fin_cases i <;> rfl
      map_smul' _ _ := by ext i; fin_cases i <;> rfl }

/-- The element `ω`. -/
def ω : CubicRing a b c d := ⟨0, 1, 0⟩

/-- The element `θ`. -/
def θ : CubicRing a b c d := ⟨0, 0, 1⟩

lemma ω_mul_θ : (ω : CubicRing a b c d) * θ = algebraMap A _ (-(a * d)) := by
  ext <;> simp [ω, θ, Algebra.algebraMap_eq_smul_one]

lemma ω_mul_ω : (ω : CubicRing a b c d) * ω =
    algebraMap A _ (-(a * c)) + b • ω - a • θ := by
  ext <;> simp [ω, θ, Algebra.algebraMap_eq_smul_one]

lemma θ_mul_θ : (θ : CubicRing a b c d) * θ =
    algebraMap A _ (-(b * d)) + d • ω - c • θ := by
  ext <;> simp [ω, θ, Algebra.algebraMap_eq_smul_one]

/-- An `A`-algebra map `R(f) → A` gives a solution of the retraction equations (4.1). -/
lemma retraction_equations (φ : CubicRing a b c d →ₐ[A] A) :
    φ ω * φ θ = -(a * d) ∧
      φ ω * φ ω = -(a * c) + b * φ ω - a * φ θ ∧
      φ θ * φ θ = -(b * d) + d * φ ω - c * φ θ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_mul, ω_mul_θ, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  · rw [← map_mul, ω_mul_ω, map_sub, map_add, AlgHom.commutes, map_smul, map_smul,
      Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, smul_eq_mul]
  · rw [← map_mul, θ_mul_θ, map_sub, map_add, AlgHom.commutes, map_smul, map_smul,
      Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, smul_eq_mul]

end CubicRing

end FppfLocal
