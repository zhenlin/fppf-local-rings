module

public import Mathlib

/-!
# The colimit construction (proof of Theorem A in §3 of the outline)

This file proves the construction abstractly.
Let `Good` be a class of countable local `R`-algebras, containing `R`, in which a monic
polynomial of positive degree always acquires a root along a local homomorphism to another good
algebra.
Then there is a local `R`-algebra `A` in which every monic polynomial of positive degree has a
root, such that every finite system of polynomial equations over `R` with a solution in `A` has a
solution in some good algebra.

The algebra `A` is the colimit of a chain `R = B₀ → B₁ → ⋯` of good algebras.
The chain dovetails as in the outline: stage `n` adjoins a root of the image of the `k`-th
polynomial over `B_j`, where `(j, k) = Nat.unpair n`.
-/

@[expose] public section

universe u

open Polynomial

namespace FppfLocal

instance instCountablePolynomial {B : Type*} [CommRing B] [Countable B] : Countable B[X] :=
  inferInstanceAs (Countable (AddMonoidAlgebra B ℕ))

namespace Colimit

variable {R : Type u} [CommRing R]

/-- A good algebra, bundled. -/
structure Stage (R : Type u) [CommRing R] (Good : ∀ (B : Type u) [CommRing B] [Algebra R B], Prop)
    where
  /-- The underlying type. -/
  carrier : Type u
  [commRing : CommRing carrier]
  [algebra : Algebra R carrier]
  good : Good carrier

attribute [instance] Stage.commRing Stage.algebra

variable {Good : ∀ (B : Type u) [CommRing B] [Algebra R B], Prop}

instance : CoeSort (Stage R Good) (Type u) := ⟨Stage.carrier⟩

/-- The hypotheses of the construction, for bundled good algebras. -/
structure Hyp (R : Type u) [CommRing R] (Good : ∀ (B : Type u) [CommRing B] [Algebra R B], Prop) :
    Prop where
  isLocalRing : ∀ S : Stage R Good, IsLocalRing S
  countable : ∀ S : Stage R Good, Countable S
  step : ∀ (S : Stage R Good) (g : Polynomial S), g.Monic → 0 < g.natDegree →
    ∃ (T : Stage R Good) (φ : S →ₐ[R] T), IsLocalHom (φ : S →+* T) ∧
      ∃ x, (g.map (φ : S →+* T)).IsRoot x

/-- Replace a polynomial that is not monic of positive degree by `X`. -/
noncomputable def fix {S : Type*} [CommRing S] (q : S[X]) : S[X] :=
  open Classical in if q.Monic ∧ 0 < q.natDegree then q else X

lemma fix_monic {S : Type*} [CommRing S] [Nontrivial S] (q : S[X]) : (fix q).Monic := by
  unfold fix; split_ifs with h
  exacts [h.1, monic_X]

lemma fix_pos {S : Type*} [CommRing S] [Nontrivial S] (q : S[X]) : 0 < (fix q).natDegree := by
  unfold fix; split_ifs with h
  exacts [h.2, by simp]

lemma fix_eq {S : Type*} [CommRing S] {q : S[X]} (h : q.Monic ∧ 0 < q.natDegree) : fix q = q := by
  unfold fix; rw [ite_eq_left h]

variable (H : Hyp R Good)

/-- The next stage: adjoin a root of `q` (or of `X`, if `q` is not monic of positive degree). -/
noncomputable def next (S : Stage R Good) (q : Polynomial S) : Stage R Good :=
  have := H.isLocalRing S
  (H.step S (fix q) (fix_monic q) (fix_pos q)).choose

/-- The map to the next stage. -/
noncomputable def nextMap (S : Stage R Good) (q : Polynomial S) : S →ₐ[R] next H S q :=
  have := H.isLocalRing S
  (H.step S (fix q) (fix_monic q) (fix_pos q)).choose_spec.choose

lemma nextMap_isLocalHom (S : Stage R Good) (q : Polynomial S) :
    IsLocalHom (nextMap H S q : S →+* next H S q) :=
  have := H.isLocalRing S
  (H.step S (fix q) (fix_monic q) (fix_pos q)).choose_spec.choose_spec.1

lemma exists_root_nextMap (S : Stage R Good) (q : Polynomial S) (hq : q.Monic)
    (hd : 0 < q.natDegree) : ∃ x, (q.map (nextMap H S q : S →+* next H S q)).IsRoot x := by
  have := H.isLocalRing S
  have h2 : ∃ x, ((fix q).map (nextMap H S q : S →+* next H S q)).IsRoot x :=
    (H.step S (fix q) (fix_monic q) (fix_pos q)).choose_spec.choose_spec.2
  obtain ⟨x, hx⟩ := h2
  exact ⟨x, by rwa [fix_eq ⟨hq, hd⟩] at hx⟩

/-- An enumeration of the polynomials over a stage. -/
noncomputable def enum (S : Stage R Good) : ℕ → Polynomial S :=
  have := H.countable S
  (exists_surjective_nat (Polynomial S)).choose

lemma enum_surjective (S : Stage R Good) : Function.Surjective (enum H S) :=
  have := H.countable S
  (exists_surjective_nat (Polynomial S)).choose_spec

/-- A stage together with the polynomials still to be treated: `todo j k` is the image of the
`k`-th polynomial over stage `j`. -/
structure State (R : Type u) [CommRing R] (Good : ∀ (B : Type u) [CommRing B] [Algebra R B], Prop)
    where
  /-- The current stage. -/
  stage : Stage R Good
  /-- The polynomials to be treated. -/
  todo : ℕ → ℕ → Polynomial stage

/-- Stage `n + 1`: adjoin a root of `todo j k`, where `(j, k) = Nat.unpair n`. -/
noncomputable def State.succ (n : ℕ) (st : State R Good) : State R Good where
  stage := next H st.stage (st.todo n.unpair.1 n.unpair.2)
  todo j k := if j ≤ n then
      (st.todo j k).map (nextMap H st.stage (st.todo n.unpair.1 n.unpair.2)).toRingHom
    else enum H _ k

variable (S₀ : Stage R Good)

/-- The chain of states. -/
noncomputable def state : ℕ → State R Good
  | 0 => ⟨S₀, fun _ k ↦ enum H S₀ k⟩
  | n + 1 => State.succ H n (state n)

/-- The `n`-th stage. -/
abbrev G (n : ℕ) : Type u := (state H S₀ n).stage

/-- The map from stage `n` to stage `n + 1`. -/
noncomputable def ι (n : ℕ) : G H S₀ n →ₐ[R] G H S₀ (n + 1) :=
  nextMap H (state H S₀ n).stage ((state H S₀ n).todo n.unpair.1 n.unpair.2)

lemma todo_succ (n j k : ℕ) : (state H S₀ (n + 1)).todo j k =
    if j ≤ n then ((state H S₀ n).todo j k).map (ι H S₀ n : G H S₀ n →+* G H S₀ (n + 1))
    else enum H (state H S₀ (n + 1)).stage k := rfl

/-- The map from stage `m` to stage `n ≥ m`. -/
noncomputable def tr {m n : ℕ} (h : m ≤ n) : G H S₀ m →ₐ[R] G H S₀ n :=
  Nat.leRecOn h (fun {k} g ↦ (ι H S₀ k).comp g) (AlgHom.id R _)

lemma tr_self (m : ℕ) : tr H S₀ (le_refl m) = AlgHom.id R _ := Nat.leRecOn_self _

lemma tr_succ {m n : ℕ} (h : m ≤ n) (h' : m ≤ n + 1) :
    tr H S₀ h' = (ι H S₀ n).comp (tr H S₀ h) := Nat.leRecOn_succ h _

lemma tr_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (tr H S₀ hjk).comp (tr H S₀ hij) = tr H S₀ (hij.trans hjk) := by
  induction k, hjk using Nat.le_induction with
  | base => rw [tr_self]; rfl
  | succ k hjk ih =>
    rw [tr_succ H S₀ hjk, tr_succ H S₀ (hij.trans hjk), AlgHom.comp_assoc, ih]

lemma tr_tr {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (x : G H S₀ i) :
    tr H S₀ hjk (tr H S₀ hij x) = tr H S₀ (hij.trans hjk) x := by
  rw [← tr_comp H S₀ hij hjk, AlgHom.comp_apply]

lemma isLocalHom_tr {m n : ℕ} (h : m ≤ n) : IsLocalHom (tr H S₀ h : G H S₀ m →+* G H S₀ n) := by
  induction n, h using Nat.le_induction with
  | base => rw [tr_self]; exact isLocalHom_id _
  | succ n h ih =>
    rw [tr_succ H S₀ h]
    have : IsLocalHom (ι H S₀ n : G H S₀ n →+* G H S₀ (n + 1)) :=
      nextMap_isLocalHom H (state H S₀ n).stage ((state H S₀ n).todo n.unpair.1 n.unpair.2)
    exact RingHom.isLocalHom_comp (ι H S₀ n : G H S₀ n →+* G H S₀ (n + 1))
      (tr H S₀ h : G H S₀ m →+* G H S₀ n)

/-- The transition maps as ring homomorphisms. -/
noncomputable def trR (i j : ℕ) (h : i ≤ j) : G H S₀ i →+* G H S₀ j := (tr H S₀ h).toRingHom

instance directedSystem : DirectedSystem (G H S₀) fun i j h ↦ trR H S₀ i j h where
  map_self i x := by simp [trR, tr_self]
  map_map k j i hij hjk x := by simp [trR, tr_tr]

/-- The colimit. -/
abbrev Lim : Type u := Ring.DirectLimit (G H S₀) fun i j h ↦ trR H S₀ i j h

/-- The map from stage `n` to the colimit. -/
noncomputable def ofR (n : ℕ) : G H S₀ n →+* Lim H S₀ := Ring.DirectLimit.of _ _ n

lemma ofR_tr {i j : ℕ} (h : i ≤ j) (x : G H S₀ i) : ofR H S₀ j (tr H S₀ h x) = ofR H S₀ i x :=
  Ring.DirectLimit.of_f (G := G H S₀) (f := fun i j h ↦ trR H S₀ i j h) h x

lemma exists_ofR (z : Lim H S₀) : ∃ n x, ofR H S₀ n x = z := Ring.DirectLimit.exists_of z

lemma exists_tr_eq_zero {n : ℕ} {x : G H S₀ n} (hx : ofR H S₀ n x = 0) :
    ∃ m, ∃ h : n ≤ m, tr H S₀ h x = 0 :=
  Ring.DirectLimit.of.zero_exact hx

noncomputable instance : Algebra R (Lim H S₀) :=
  ((ofR H S₀ 0).comp (algebraMap R (G H S₀ 0))).toAlgebra

lemma algebraMap_lim (n : ℕ) (r : R) :
    algebraMap R (Lim H S₀) r = ofR H S₀ n (algebraMap R (G H S₀ n) r) := by
  change ofR H S₀ 0 (algebraMap R (G H S₀ 0) r) = _
  rw [← ofR_tr H S₀ (Nat.zero_le n), AlgHom.commutes]

/-- The map from stage `n` to the colimit, as an algebra map. -/
noncomputable def ofA (n : ℕ) : G H S₀ n →ₐ[R] Lim H S₀ :=
  { ofR H S₀ n with commutes' := fun r ↦ (algebraMap_lim H S₀ n r).symm }

lemma ofA_apply (n : ℕ) (x : G H S₀ n) : ofA H S₀ n x = ofR H S₀ n x := rfl

lemma isUnit_of_isUnit_ofR {n : ℕ} {y : G H S₀ n} (hy : IsUnit (ofR H S₀ n y)) : IsUnit y := by
  obtain ⟨z, hz⟩ := hy.exists_right_inv
  obtain ⟨m, w, rfl⟩ := exists_ofR H S₀ z
  have h0 : ofR H S₀ (max n m)
      (tr H S₀ (le_max_left n m) y * tr H S₀ (le_max_right n m) w - 1) = 0 := by
    rw [map_sub, map_mul, ofR_tr, ofR_tr, hz, map_one, sub_self]
  obtain ⟨l, hl, hl0⟩ := exists_tr_eq_zero H S₀ h0
  rw [map_sub, map_mul, map_one, tr_tr, tr_tr, sub_eq_zero] at hl0
  have := isLocalHom_tr H S₀ ((le_max_left n m).trans hl)
  exact (isUnit_map_iff (tr H S₀ ((le_max_left n m).trans hl) : G H S₀ n →+* G H S₀ l) y).1
    (IsUnit.of_mul_eq_one _ hl0)

lemma isLocalRing : IsLocalRing (Lim H S₀) := by
  have : ∀ n, IsLocalRing (G H S₀ n) := fun n ↦ H.isLocalRing _
  have : Nontrivial (Lim H S₀) := by
    refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
    have hu : IsUnit (ofR H S₀ 0 0) := by rw [map_zero, h]; exact isUnit_one
    exact not_isUnit_zero (isUnit_of_isUnit_ofR H S₀ hu)
  refine IsLocalRing.of_nonunits_add fun a b ha hb ↦ ?_
  obtain ⟨i, x, rfl⟩ := exists_ofR H S₀ a
  obtain ⟨j, y, rfl⟩ := exists_ofR H S₀ b
  rw [← ofR_tr H S₀ (le_max_left i j), ← ofR_tr H S₀ (le_max_right i j), ← map_add]
  intro hu
  have hx : tr H S₀ (le_max_left i j) x ∈ nonunits _ := fun hx ↦
    ha (by rw [← ofR_tr H S₀ (le_max_left i j)]; exact hx.map _)
  have hy : tr H S₀ (le_max_right i j) y ∈ nonunits _ := fun hy ↦
    hb (by rw [← ofR_tr H S₀ (le_max_right i j)]; exact hy.map _)
  exact IsLocalRing.nonunits_add hx hy (isUnit_of_isUnit_ofR H S₀ hu)

lemma todo_eq (n : ℕ) : ∀ j (hj : j ≤ n) (k : ℕ), (state H S₀ n).todo j k =
    (enum H (state H S₀ j).stage k).map (tr H S₀ hj : G H S₀ j →+* G H S₀ n) := by
  induction n with
  | zero =>
    intro j hj k
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    rw [tr_self]
    exact (Polynomial.map_id).symm
  | succ n ih =>
    intro j hj k
    rw [todo_succ]
    split_ifs with h
    · rw [ih j h, Polynomial.map_map, tr_succ H S₀ h hj]
      rfl
    · obtain rfl : j = n + 1 := le_antisymm hj (Nat.lt_of_not_le h)
      rw [tr_self]
      exact (Polynomial.map_id).symm

lemma aic (p : Polynomial (Lim H S₀)) (hp : p.Monic) (hd : 0 < p.natDegree) :
    ∃ x, p.IsRoot x := by
  have : ∀ n, IsLocalRing (G H S₀ n) := fun n ↦ H.isLocalRing _
  have := isLocalRing H S₀
  obtain ⟨i, q, hq⟩ := Ring.DirectLimit.Polynomial.exists_of p
  change q.map (ofR H S₀ i) = p at hq
  set n := p.natDegree
  -- A monic lift of `p` to stage `i`.
  set q' : Polynomial (G H S₀ i) := X ^ n + ∑ m : Fin n, C (q.coeff m) * X ^ (m : ℕ)
  have hq'monic : q'.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have hq'map : q'.map (ofR H S₀ i) = p := by
    rw [hp.as_sum, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum,
      Finset.sum_range (fun m ↦ C (p.coeff m) * X ^ m)]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, ← coeff_map, hq]
  have hq'deg : q'.natDegree = n := by
    rw [← hq'monic.natDegree_map (ofR H S₀ i), hq'map]
  -- The lift is the `k`-th polynomial over stage `i`; it is treated at stage `N = ⟨i, k⟩`.
  obtain ⟨k, hk⟩ := enum_surjective H (state H S₀ i).stage q'
  set N := Nat.pair i k
  have hiN : i ≤ N := Nat.left_le_pair i k
  have htodo : (state H S₀ N).todo N.unpair.1 N.unpair.2 =
      q'.map (tr H S₀ hiN : G H S₀ i →+* G H S₀ N) := by
    simp only [N, Nat.unpair_pair]
    rw [todo_eq H S₀ _ i hiN k, hk]
  obtain ⟨x, hx⟩ : ∃ x : G H S₀ (N + 1), (((state H S₀ N).todo N.unpair.1 N.unpair.2).map
      (ι H S₀ N : G H S₀ N →+* G H S₀ (N + 1))).IsRoot x :=
    exists_root_nextMap H (state H S₀ N).stage
    ((state H S₀ N).todo N.unpair.1 N.unpair.2)
    (by rw [htodo]; exact hq'monic.map _)
    (by rw [htodo, hq'monic.natDegree_map, hq'deg]; exact hd)
  refine ⟨ofR H S₀ (N + 1) x, ?_⟩
  rw [htodo, Polynomial.map_map] at hx
  change (q'.map ((ι H S₀ N : G H S₀ N →+* G H S₀ (N + 1)).comp
    (tr H S₀ hiN : G H S₀ i →+* G H S₀ N))).IsRoot x at hx
  have hcomp : (ofR H S₀ (N + 1)).comp ((ι H S₀ N : G H S₀ N →+* G H S₀ (N + 1)).comp
      (tr H S₀ hiN : G H S₀ i →+* G H S₀ N)) = ofR H S₀ i := by
    ext y
    have : (ι H S₀ N) ((tr H S₀ hiN) y) = tr H S₀ (hiN.trans N.le_succ) y := by
      rw [tr_succ H S₀ hiN]; rfl
    simp only [RingHom.comp_apply, RingHom.coe_coe, this]
    exact ofR_tr H S₀ _ y
  rw [← hq'map, ← hcomp, ← Polynomial.map_map, IsRoot, eval_map, eval₂_at_apply, hx.eq_zero,
    map_zero]

lemma transfer (σ ι' : Type) [Finite σ] [Finite ι'] (ps : ι' → MvPolynomial σ R)
    (x : σ → Lim H S₀) (hx : ∀ i, MvPolynomial.aeval x (ps i) = 0) :
    ∃ n, ∃ y : σ → G H S₀ n, ∀ i, MvPolynomial.aeval y (ps i) = 0 := by
  choose n y hy using fun s ↦ exists_ofR H S₀ (x s)
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  have hN' : ∀ s, n s ≤ N := fun s ↦ hN ⟨s, rfl⟩
  set y' : σ → G H S₀ N := fun s ↦ tr H S₀ (hN' s) (y s)
  have hxy : (fun s ↦ ofA H S₀ N (y' s)) = x := by
    ext s
    simp only [y', ofA_apply, ofR_tr, hy]
  have h0 : ∀ i, ofR H S₀ N (MvPolynomial.aeval y' (ps i)) = 0 := fun i ↦ by
    rw [← ofA_apply, MvPolynomial.comp_aeval_apply, hxy, hx]
  choose M hM hM0 using fun i ↦ exists_tr_eq_zero H S₀ (h0 i)
  obtain ⟨M', hM'⟩ := (Set.finite_range M).bddAbove
  have hM'' : ∀ i, M i ≤ max N M' := fun i ↦ (hM' ⟨i, rfl⟩).trans (le_max_right _ _)
  refine ⟨max N M', fun s ↦ tr H S₀ (le_max_left N M') (y' s), fun i ↦ ?_⟩
  rw [← MvPolynomial.comp_aeval_apply, ← tr_tr H S₀ (hM i) (hM'' i), hM0, map_zero]

end Colimit

/-- **The colimit construction.** -/
theorem exists_aic_colimit (R : Type u) [CommRing R]
    (Good : ∀ (B : Type u) [CommRing B] [Algebra R B], Prop)
    (hR : Good R)
    (hlocal : ∀ (B : Type u) [CommRing B] [Algebra R B], Good B → IsLocalRing B)
    (hcount : ∀ (B : Type u) [CommRing B] [Algebra R B], Good B → Countable B)
    (hstep : ∀ (B : Type u) [CommRing B] [Algebra R B], Good B →
      ∀ g : B[X], g.Monic → 0 < g.natDegree →
        ∃ (C : Type u) (_ : CommRing C) (_ : Algebra R C) (φ : B →ₐ[R] C),
          Good C ∧ IsLocalHom (φ : B →+* C) ∧ ∃ x, (g.map (φ : B →+* C)).IsRoot x) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A),
      IsLocalRing A ∧
      (∀ p : A[X], p.Monic → 0 < p.natDegree → ∃ x, p.IsRoot x) ∧
      ∀ (σ ι : Type) [Finite σ] [Finite ι] (ps : ι → MvPolynomial σ R) (x : σ → A),
        (∀ i, MvPolynomial.aeval x (ps i) = 0) →
          ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B), Good B ∧
            ∃ y : σ → B, ∀ i, MvPolynomial.aeval y (ps i) = 0 := by
  let H : Colimit.Hyp R Good :=
    ⟨fun S ↦ hlocal S S.good, fun S ↦ hcount S S.good, fun S g hg hd ↦ by
      obtain ⟨C, _, _, φ, hC, hφ, hx⟩ := hstep S S.good g hg hd
      exact ⟨⟨C, hC⟩, φ, hφ, hx⟩⟩
  let S₀ : Colimit.Stage R Good := ⟨R, hR⟩
  refine ⟨Colimit.Lim H S₀, inferInstance, inferInstance, Colimit.isLocalRing H S₀,
    Colimit.aic H S₀, fun σ ι _ _ ps x hx ↦ ?_⟩
  obtain ⟨n, y, hy⟩ := Colimit.transfer H S₀ σ ι ps x hx
  exact ⟨_, inferInstance, inferInstance, (Colimit.state H S₀ n).stage.good, y, hy⟩

end FppfLocal
