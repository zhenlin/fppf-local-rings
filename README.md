# An AIC local ring that is not fppf-local: a Lean formalisation

A commutative ring is *absolutely integrally closed* (AIC) if every monic polynomial of positive degree has a root.
A local ring is *fppf-local* if every faithfully flat, finitely presented algebra over it has an algebra map back to it; these are the local rings classified by the big fppf topos.
Every fppf-local ring is AIC.
Wraith conjectured that the fppf topos classifies algebraically closed local rings (*Generic Galois theory of local rings*, Lecture Notes in Math. 753 (1979), p. 743), and Schröer asked whether every AIC local ring is fppf-local (*Points in the fppf topology*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 17 (2017), p. 433).
This project proves in Lean 4 that it does not.

## The statements

[`FppfLocal/Statement.lean`](FppfLocal/Statement.lean) states and proves:

```lean
theorem FppfLocal.exists_aic_free_rank_three_no_section (F : Type u) [Field F] [Countable F] :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra F A),
      IsLocalRing A ∧
      (∀ p : A[X], p.Monic → 0 < p.natDegree → ∃ x : A, p.IsRoot x) ∧
      ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B),
        Nonempty (Module.Basis (Fin 3) A B) ∧ IsEmpty (B →ₐ[A] A)

theorem FppfLocal.exists_aic_not_fppfLocal :
    ∃ (A : Type) (_ : CommRing A),
      IsLocalRing A ∧
      (∀ p : A[X], p.Monic → 0 < p.natDegree → ∃ x : A, p.IsRoot x) ∧
      ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B),
        Module.FaithfullyFlat A B ∧ Algebra.FinitePresentation A B ∧ IsEmpty (B →ₐ[A] A)
```

Both statements use Mathlib definitions only.
Rank three is the least possible: over an AIC local ring, every free algebra of rank one or two has a retraction (an easy remark, not formalised).
[`FppfLocal/StatementChecks.lean`](FppfLocal/StatementChecks.lean) checks that neither clause of the first statement is vacuous.

## What to trust

- `#print axioms` for both theorems lists only `propext`, `Classical.choice` and `Quot.sound`.
- The one deep input is Grothendieck's theorem that the punctured spectrum of a complete intersection of dimension at least four has trivial Picard group (SGA 2, Exp. XI, Théorème 3.13(ii); [Stacks, Tag 0F2I](https://stacks.math.columbia.edu/tag/0F2I)).
  It comes from Axiom Math's Lean formalisation of the Stacks Project ([github.com/AxiomMath/Stacks](https://github.com/AxiomMath/Stacks)), whose `StacksFrontier` part is kernel-checked but, by its authors' account, not human-reviewed.
  Its definitions occur only inside the proof, so the result depends on Lean's kernel and Mathlib's definitions, not on Axiom's definitions being faithful.
- [`Challenge.lean`](Challenge.lean) repeats the two statements over Mathlib alone, with `sorry`, and [`comparator.json`](comparator.json) configures `lake comparator` to check that `FppfLocal.Statement` proves exactly these statements with the three standard axioms.
  This rules out any import of the proof changing what the statements mean.
- `lake comparator --paranoid` (run on a 16-core Linux machine with 64 GiB of memory) confirmed that the statements match and use only those axioms, and all six kernels it runs (Lean's default and paranoid checkers, lean4lean, nanoda, con-ron and con-leche) accepted all 122,576 declarations of the proof, dependencies included.
  Lean's own export checker takes about 23 minutes and at most 5 GiB of memory.
- Axiom's library is pinned through a fork with one proof changed (see [Building](#building)).
  Unchanged, one theorem in it, `Stacks.Algebraization.completionProjection_naturality`, closes a step by `rfl` through the `@[no_expose]` definition `completionFunctor`.
  That step is cheap when Axiom's library is compiled, because the definition cannot be unfolded there, but any checker replaying an export can unfold it and runs out of memory.
  This is why Lean's checkers ran out of memory on the first release, `v1.0`.
  The fork replaces that `rfl` with `(Category.assoc _ _ _).symm`; no statement changes.

## Building

Lean `v4.37.0-rc1`, Mathlib at `6b934b0b2183659763bd0716608b0d4dd9a81cb4` and Axiom's Stacks library, all pinned in [`lakefile.toml`](lakefile.toml) and [`lake-manifest.json`](lake-manifest.json).
These are the Lean and Mathlib versions that Axiom's library uses.
Axiom's library is pinned through the fork [`zhenlin/Stacks`](https://github.com/zhenlin/Stacks) at `2ad697e63ca75c5317479d327eb935207a3ce924`.
This is Axiom's `0fda22615cc667db43a1f335ab21abba659c976e` plus a one-line change to one proof, so that Lean's kernel can replay the export within memory.
The change is proposed upstream as [AxiomMath/Stacks#34](https://github.com/AxiomMath/Stacks/pull/34).

```
lake exe cache get
LEAN_NUM_THREADS=8 lake build
```

Mathlib comes from its cache, but Axiom's library has none: about 6,900 of its modules must be compiled.
On a 16-core Linux machine with 64 GiB of memory and 8 workers this took about 70 minutes.
Each Lean process needs several GiB of memory (about 6 GiB on macOS), so on a 16 GiB machine use `LEAN_NUM_THREADS=1` and expect several hours.
Compiled output is portable between Linux and macOS with the same toolchain: a build made on one machine can be copied into `.lake/` on the other, after which `lake build --no-build` reports everything up to date.

To check the statements and run Lean's kernel together with the external checkers bundled with this toolchain (Linux with `bubblewrap`):

```
lake comparator --paranoid
```

## Outline of the proof

The Lean comments refer to this outline.
All rings are commutative.

### 1. The cubic algebra

For elements `a, b, c, d` of a ring `B`, the cubic algebra `R(f)` of the binary cubic form `f = a x³ + b x² y + c x y² + d y³` is free on `1, ω, θ` with
`ω θ = -a d`, `ω² = -a c + b ω - a θ`, `θ² = -b d + d ω - c θ`.
A `B`-algebra map `R(f) → B` is the same as a solution `(λ, μ)` in `B` of the *retraction equations*

  (4.1)  `λ μ = -a d`,  `λ² = -a c + b λ - a μ`,  `μ² = -b d + d λ - c μ`.

Put `M(λ, μ)` for the `3 × 2` matrix with rows `(a, λ)`, `(μ, -d)` and `(λ - b, -(μ + c))`.

- **Lemma 1.1.** The three `2 × 2` minors of `M(λ, μ)` are minus the three equations (4.1), and its entries generate an ideal containing `a, b, c, d`.
- **Lemma 1.2.** If `M(λ, μ) = v wᵀ`, then `f = (w₁ x + w₂ y)(v₁ x² - v₃ x y - v₂ y²)`.

### 2. The obstruction

Let `(B, 𝔫)` be a noetherian local ring with punctured spectrum `U_B = Spec B ∖ {𝔫}`.

- **Lemma 2.1.** If `depth B ≥ 2` and `Pic(U_B) = 0`, every matrix over `B` with vanishing `2 × 2` minors and entries cutting out at most the closed point is a column times a row.
  The rows span a line bundle on `U_B`; a global generator and the coefficients of the rows are sections over `U_B`, which extend to `B` since `depth B ≥ 2`.
- **Lemma 2.2.** If the coefficients of `f` generate an `𝔫`-primary ideal and `f` is a linear form times a quadratic form, then `dim B ≤ 3`, by Krull's height theorem applied to the coefficients of one of the factors.
- **Proposition 2.3.** If `dim B = 4`, `depth B ≥ 2`, `Pic(U_B) = 0` and `a, b, c, d` is a system of parameters, then (4.1) has no solution in `B`.

In Lean, Lemma 2.1 is proved with the Picard condition in Čech form (every unit cocycle on a cover by distinguished opens is a coboundary), and the extension of sections uses a regular pair instead of the depth.

### 3. The construction

Let `F` be a countable field and `O = F[a, b, c, d]` localised at `(a, b, c, d)`.
An `O`-algebra is *admissible* if it is obtained from `O` by finitely many steps `B ↦ (B[X]/(g))_𝔑`, with `g` monic of positive degree and `𝔑` a maximal ideal.

- **Lemma 3.1.** An admissible ring is a noetherian local complete intersection of dimension at least `4`, in which `a, b, c, d` cut out the closed point and the first two form a weakly regular sequence.
  Each step is syntomic, so the complete-intersection property passes from the regular ring `O` to every admissible ring; Grothendieck's theorem then gives `Pic(U_B) = 0`.
- **Lemma 3.2.** A monic polynomial of positive degree over an admissible ring acquires a root in an admissible extension, along a local homomorphism.

**Theorem A.** Admissible rings are countable, so a dovetailed chain `O = B₀ → B₁ → ⋯` of admissible rings can give every monic polynomial over every stage a root at a later stage.
The colimit `A` is local and AIC.
A solution of (4.1) in `A` would already exist at some stage, contradicting Proposition 2.3.
So `R(f) ⊗_O A` is free of rank three with no `A`-algebra map to `A`.

## Files

| File | Contents |
| --- | --- |
| [`Statement.lean`](FppfLocal/Statement.lean) | the two statements, proved from the rest |
| [`StatementChecks.lean`](FppfLocal/StatementChecks.lean) | non-vacuity checks |
| [`CubicRing.lean`](FppfLocal/CubicRing.lean) | the cubic algebra `R(f)` and the equations (4.1) |
| [`RankOne.lean`](FppfLocal/RankOne.lean) | Lemmas 1.1, 1.2, 2.2 and Proposition 2.3, with the conclusion of Lemma 2.1 as a hypothesis |
| [`Base.lean`](FppfLocal/Base.lean) | the base ring `O` and the height of its maximal ideal |
| [`Admissible.lean`](FppfLocal/Admissible.lean) | admissible rings, Lemma 3.1 apart from complete intersections, Lemma 3.2 |
| [`Construction.lean`](FppfLocal/Construction.lean) | the colimit construction, abstractly |
| [`Conditional.lean`](FppfLocal/Conditional.lean) | Theorem A assuming the conclusion of Lemma 2.1 on admissible rings |
| [`PuncturedPicard.lean`](FppfLocal/PuncturedPicard.lean) | Lemma 2.1 from the Čech Picard condition |
| [`Hartogs.lean`](FppfLocal/Hartogs.lean), [`AdmissibleHartogs.lean`](FppfLocal/AdmissibleHartogs.lean) | extension of sections across the closed point, using a regular pair |
| [`PicardConditional.lean`](FppfLocal/PicardConditional.lean) | Theorem A assuming the Čech Picard condition on admissible rings |
| [`CompleteIntersection.lean`](FppfLocal/CompleteIntersection.lean) | admissible rings are complete intersections; Grothendieck's theorem applied |
| [`CocycleAlgebra.lean`](FppfLocal/CocycleAlgebra.lean), [`PicardTrivial.lean`](FppfLocal/PicardTrivial.lean) | trivial Picard group implies the Čech Picard condition, by gluing with Axiom's library |

## Sources and provenance

- The conjecture refuted, on the reading of algebraic closedness as the root condition, is Wraith's (1979, p. 743), and the question answered is Schröer's (2017, p. 433); see the references above.
  Blechschmidt's thesis (arXiv:2111.03685, §21.2) gives an elementary axiomatisation of fppf-local rings and records the question as open.
- The construction and proof are new as far as we know: a targeted search of the literature, MathOverflow and Mathematics Stack Exchange found no earlier answer, but novelty has not been established beyond that.
  They are written up in the paper of the same title, [Hexagon 2612.01253](https://hexagonmath.org/2612.01253v1), which describes release `v1.0`.
- The mathematics and this formalisation were produced by AI systems (Anthropic's Claude Opus 5.5, OpenAI's GPT-6.2 and GPT-6, Google's Gemini 4) under the direction of Zhen Lin Low, who did not devise the mathematics or write the Lean code and has not followed the algebro-geometric proof.
  The roles of each system and the review history are in [`formalization.yaml`](formalization.yaml).
- Related formalisation: Axiom Math's Stacks library, which this project builds on for Grothendieck's theorem; nothing here is a port of an earlier formalisation of this result.

## Licence

This project is dedicated to the public domain under [CC0 1.0 Universal](LICENSE), with one exception: the proof of `FppfLocal.syntomic_adjoinRoot` in [`CompleteIntersection.lean`](FppfLocal/CompleteIntersection.lean) is adapted from `Deformation.syntomic_quotient_X_sq` in Axiom Math's Stacks library and remains under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0).
The dependencies, Mathlib and Axiom Math's Stacks library (through the fork described under [Building](#building)), are not included here; Lake fetches them, and each is distributed under the Apache License 2.0.
