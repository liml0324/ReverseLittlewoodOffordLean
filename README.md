# Reverse Littlewood–Offord in Lean

A Lean 4 formalization of the exact planar reverse Littlewood–Offord probability at radius one, accompanying the manuscript **The exact planar reverse Littlewood–Offord probability at radius one**.

The project formalizes both a universal lower bound and a matching extremal construction, together with the geometric, combinatorial, and analytic lemmas needed to establish the exact minimum.

## Main result

Let $V=(v_1,\ldots,v_n)$ be an indexed family of unit vectors in $\mathbb{R}^2$, and let $\varepsilon_1,\ldots,\varepsilon_n$ be independent uniform signs. Define

$$
G(V)=\#\left\{\varepsilon\in\{-1,1\}^n:
\left\|\sum_{i=1}^n\varepsilon_i v_i\right\|_2\le1\right\},
\qquad
p_n(1)=2^{-n}\min_{V\in(S^1)^n}G(V).
$$

Signings are counted separately even if some vectors or signed sums coincide. The unit disk is closed, so equality at radius one is included.

For every odd $n=2m+1\ge5$, the formalized main theorem establishes

$$
\boxed{\min_{V\in(S^1)^n}G(V)=2^{m-1}
\quad\text{and}\quad
p_n(1)=2^{-(n+3)/2}.}
$$

The minimum is attained by a family of rational unit vectors with pairwise distinct projective directions such that no signed sum has norm exactly one. The formalization also establishes

$$
p_1(1)=1,\qquad p_3(1)=\frac14,\qquad
p_n(1)=0\quad(n>0\text{ even}),
$$

and

$$
\lim_{\substack{n\to\infty\\ n\ \mathrm{odd}}}
p_n(1)^{1/n}=\frac1{\sqrt2}.
$$

The main statements are in [`ReverseLittlewoodOfford/Main.lean`](ReverseLittlewoodOfford/Main.lean), under the namespace `ReverseLittlewoodOfford`:

- `main_theorem` — exact minimum count, exact probability, and rational, boundary-free attainment with distinct projective directions, for $n=2m+1$ and $m\ge2$.
- `odd_minimum` — the same result stated for arbitrary odd $n\ge5$.
- `odd_probability_limit` — the exponential rate along odd sizes.

## Proof strategy

**Lower bound.** Choose an unpaired anchor direction that minimizes the total arc length of a consecutive pairing on the projective circle. Bounds on paired arc lengths control the geometry of chord sums. A monotone matching of sign choices, obtained using Harris's inequality and Hall's theorem, partitions the paired signings into blocks in which at least half of the choices admit a completion by an anchor sign. This gives at least $2^{m-1}$ successful labeled signings.

**Sharpness.** Start with a five-entry integer construction and append pairs at separated scales, doubling the number of negative quadratic comparisons on the total-sign-one layer at each step. An explicit rational parametrization of the unit circle, with quantitative error bounds, turns these comparisons into exact norm comparisons and excludes boundary equality. A rational perturbation yields distinct projective directions while preserving the count.

## Repository layout

| Path | Description |
| --- | --- |
| [`main.tex`](main.tex) | Manuscript and mathematical proof. |
| [`review.md`](review.md) | English correspondence review of all ten numbered manuscript results, including verification evidence and supplementary Lean checks. |
| [`ReverseLittlewoodOfford.lean`](ReverseLittlewoodOfford.lean) | Top-level import for the formalization. |
| [`ReverseLittlewoodOfford/`](ReverseLittlewoodOfford/) | Lean definitions, lemmas, constructions, and main theorems. |
| [`scripts/check.sh`](scripts/check.sh) | Full build, per-file elaboration, declaration checks, and transitive axiom audit. |
| [`scripts/Targets.lean`](scripts/Targets.lean) | Inventory of project declarations checked by Lean. |
| [`scripts/LibraryTypes.lean`](scripts/LibraryTypes.lean) | Checks of the mathlib interfaces used in the proof. |
| [`scripts/Audit.lean`](scripts/Audit.lean) | Audit of the axioms on which the mathematical declarations depend. |
| [`lean-toolchain`](lean-toolchain), [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json) | Pinned toolchain, Lake project configuration, and dependency lock. |

Key parts of the Lean development:

| Topic | Modules |
| --- | --- |
| Planar model and signed sums | [Plane](ReverseLittlewoodOfford/Plane.lean), [Signs](ReverseLittlewoodOfford/Signs.lean), [Angles](ReverseLittlewoodOfford/Angles.lean) |
| Anchor selection and geometry | [Prefix](ReverseLittlewoodOfford/Prefix.lean), [Kernel](ReverseLittlewoodOfford/Kernel.lean), [Geometry](ReverseLittlewoodOfford/Geometry.lean), [GapDeriv](ReverseLittlewoodOfford/GapDeriv.lean), [Support](ReverseLittlewoodOfford/Support.lean), [Location](ReverseLittlewoodOfford/Location.lean), [Subfamily](ReverseLittlewoodOfford/Subfamily.lean) |
| Matching and counting | [Matching](ReverseLittlewoodOfford/Matching.lean), [ClassPairs](ReverseLittlewoodOfford/ClassPairs.lean), [Blocks](ReverseLittlewoodOfford/Blocks.lean), [Counting](ReverseLittlewoodOfford/Counting.lean), [Lower](ReverseLittlewoodOfford/Lower.lean) |
| Extremal construction | [Integer](ReverseLittlewoodOfford/Integer.lean), [Rational](ReverseLittlewoodOfford/Rational.lean), [Attainment](ReverseLittlewoodOfford/Attainment.lean) |
| Exact values and asymptotics | [Three](ReverseLittlewoodOfford/Three.lean), [Main](ReverseLittlewoodOfford/Main.lean), [Plane](ReverseLittlewoodOfford/Plane.lean) |

## Build and verify

The project uses **Lean 4.19.0** and **mathlib v4.19.0**. The Lean toolchain is selected by `lean-toolchain`, and dependency revisions are pinned in `lake-manifest.json`.

Install [elan](https://github.com/leanprover/elan), the Lean toolchain manager, and ensure that `git` and `bash` are available. With access to this repository, run:

```bash
git clone https://github.com/liml0324/ReverseLittlewoodOffordLean.git
cd ReverseLittlewoodOffordLean
lake exe cache get
lake build
```

To reproduce the full verification workflow, run:

```bash
bash scripts/check.sh
```

The script builds the library, elaborates the Lean sources individually with warnings treated as errors, checks the listed library interfaces and project declarations, and audits the transitive axioms of the mathematical declarations.

To inspect the main statements interactively, create a Lean file in the project root containing:

```lean
import ReverseLittlewoodOfford

#check ReverseLittlewoodOfford.main_theorem
#check ReverseLittlewoodOfford.odd_minimum
#check ReverseLittlewoodOfford.odd_probability_limit

#print axioms ReverseLittlewoodOfford.main_theorem
#print axioms ReverseLittlewoodOfford.odd_minimum
#print axioms ReverseLittlewoodOfford.odd_probability_limit
```

## Verification status

The verification recorded on 2026-12-03 reports:

- Successful `lake build` and direct source checks of all 20 component modules and the top-level module.
- Successful checks of 39 library interfaces and 119 project declarations.
- A passing transitive axiom audit of 281 mathematical declarations, with no dependency on `sorryAx` or axioms outside the allowlist.
- Correspondence checks for all ten numbered results in the manuscript, including the exact forms of Harris's inequality and Hall's theorem.

The axiom allowlist consists of the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. See [`review.md`](review.md) for the detailed results, the paper-to-Lean correspondence, and the supplementary checks.

The manuscript is the reference for the mathematical statements and their numbering; the Lean sources provide the machine-checked proofs.
