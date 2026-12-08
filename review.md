# Review of the Manuscript and Its Lean Formalization

**Review conclusion (2026-12-03): Passed.** This review covers the five sections and all **ten numbered results** in [`main.tex`](main.tex). The correspondence review found no strengthened hypotheses, weakened conclusions, or proof gaps in the main theorem, its lower and upper bounds, or the preliminary results. Harris's inequality is established by a project declaration, and Hall's theorem is supplied by the pinned version of mathlib. The exact forms used in the manuscript have also been checked in Lean.

## Preliminaries and technical conventions

1. **Harris's inequality (Lemma 2.1).** For every $k\ge0$ and two upper sets $C,D$, `harris_cube` gives $|C||D|\le 2^k|C\cap D|$. The sign cube has $2^k$ labeled elements; normalizing by its cardinality yields $\Pr(C)\Pr(D)\le\Pr(C\cap D)$. The appendix verifies this implication in probability form, including $k=0$. The manuscript cites Harris, and Lean uses mathlib's Harris–Kleitman inequality. [Manuscript](main.tex#L228) · [Cardinality form](ReverseLittlewoodOfford/Matching.lean#L89) · [Uniform probability](ReverseLittlewoodOfford/Plane.lean#L40)
2. **Hall's theorem (Theorem 2.2).** For finite sets $X,Y$ of equal cardinality and an adjacency relation $r$, mathlib derives an injective map $X\to Y$ along the edges from the condition $|S|\le|N(S)|$ for every $S\subseteq X$. Equal finite cardinalities make the map bijective, so its edges cover every vertex exactly once. The appendix verifies this full general statement. In `match_upper_half`, the project establishes the neighborhood condition for every $S$ and explicitly uses equal cardinalities to obtain a bijection. Both preliminary results used in Lemma 4.1 are therefore justified. [Manuscript](main.tex#L262) · [Hall condition and its application](ReverseLittlewoodOfford/Matching.lean#L12) · [Application in the manuscript](main.tex#L614)
3. **Planar transformations and labels.** Section 2 records the invariance of the count under reindexing, individual sign reversals, and common rotations. Lean represents rotations about the origin by multiplication by a unit complex number and individual sign reversals by Boolean signs. The appendix checks $G(V')=G(V)$ when all three transformations are applied together. The declaration `sorted_representatives` sorts by a permutation of the original labels, so coincident directions are still counted separately. [Manuscript](main.tex#L193) · [Three invariance declarations](ReverseLittlewoodOfford/Angles.lean#L12) · [Labeled sorting](ReverseLittlewoodOfford/Angles.lean#L70)
4. **Convexity and the zero-weight tie rule.** The explanation following (3.4) distinguishes evenness, the value at zero, the second derivative in the interior, and the justification of convexity on the closed interval, including the boundary case $2t_i=1$. In Lemma 4.1, sign choices with $W=0$ are split according to the last coordinate. Lean uses an arbitrary fixed coordinate. Even when all weights vanish, the upper half is still an upper set, and global sign reversal still exchanges the two halves. These are precisely the properties needed for the matching argument. [Convexity in the manuscript](main.tex#L383) · [Closed-interval convexity](ReverseLittlewoodOfford/Geometry.lean#L24) · [Second derivative](ReverseLittlewoodOfford/GapDeriv.lean#L21) · [Tie rule in the manuscript](main.tex#L603) · [Lean tie rule](ReverseLittlewoodOfford/Matching.lean#L108)

## Correspondence of the ten numbered results

| Manuscript result | Verified statement and proof details | Lean evidence |
|---|---|---|
| [Theorem 1.1](main.tex#L97) | For every odd $n=2m+1\ge5$, the minimum count is $2^{m-1}$ and the minimum probability is $2^{-(n+3)/2}$. A single family of rational unit vectors attains the minimum and excludes boundary equality for every signing. | [`main_theorem`](ReverseLittlewoodOfford/Main.lean#L24) · [`odd_minimum`](ReverseLittlewoodOfford/Main.lean#L52) |
| [Lemma 2.1](main.tex#L228) | Two upper-set events are positively correlated under the uniform distribution on the sign cube in arbitrary dimension. | [`harris_cube`](ReverseLittlewoodOfford/Matching.lean#L89) and `harrisProbability` in the appendix |
| [Theorem 2.2](main.tex#L262) | Every finite bipartite graph with equally sized parts satisfying Hall's neighborhood condition has a perfect matching. The project obtains an injection along the edges from the library theorem and uses equal cardinalities to establish surjectivity. | [Library interfaces](scripts/LibraryTypes.lean#L13) · [Application](ReverseLittlewoodOfford/Matching.lean#L54) and `hallPerfect` in the appendix |
| [Lemma 3.1](main.tex#L306) | A minimum-cost anchor is selected from an arbitrary input. The paired interval lengths in a prefix or suffix of length $s$ are at most $s/2$. The integral bound for a nonnegative, nonincreasing $C^1$ kernel holds for both the original and reflected sets. | [Anchor construction](ReverseLittlewoodOfford/Prefix.lean#L69) · [`length_and_weighted_bounds`](ReverseLittlewoodOfford/Prefix.lean#L233) |
| [Lemma 3.2](main.tex#L391) | Every paired sum is within distance one of the anchor segment. Both coordinate bounds and the equivalence between admissible completion and $f(B)\le\lvert A\rvert$ hold. Equality is included in the closed disk. | [`location`](ReverseLittlewoodOfford/Location.lean#L125) · [`location_segment`](ReverseLittlewoodOfford/Location.lean#L167) |
| [Lemma 3.3](main.tex#L521) | Every subfamily of either the positive or negative class satisfies $0\le b(J)\le1/2$ and $f(2b(J))\le2a(J)$. The weak sign conditions allow zero vertical components. | [`subfamily_displacement`](ReverseLittlewoodOfford/Subfamily.lean#L148) |
| [Lemma 4.1](main.tex#L589) | For $k\ge1$ and nonnegative weights, the entire cube can be partitioned into coordinatewise ordered pairs whose weighted sums straddle zero. An equivalence ensures that each signing occurs exactly once. | [`monotone_matching`](ReverseLittlewoodOfford/Matching.lean#L108) · [`matching_partition`](ReverseLittlewoodOfford/ClassPairs.lean#L21) |
| [Proposition 4.2](main.tex#L647) | At least two labeled choices in each block of four admit completion. The original signs can be recovered from the second endpoint of each pair, yielding an injection even for zero-length chords. Consequently, $G(V)\ge2^{m-1}$ for every $m\ge1$ and every original family. | [`two_of_four`](ReverseLittlewoodOfford/Blocks.lean#L20) · [`paired_lower`](ReverseLittlewoodOfford/Counting.lean#L22) · [Injection and universal lower bound](ReverseLittlewoodOfford/Lower.lean#L40) |
| [Lemma 5.1](main.tex#L783) | The five-entry tuple $(-4,-3,0,3,4)$ has exactly one negative value on the total-sign-one layer. With $T=\sum_i\lvert\lambda_i\rvert$, appending two entries equal to $3T$ doubles the negative count and preserves nonvanishing. Induction yields $2^{(n-5)/2}$ negative values. | [Five-entry base case](ReverseLittlewoodOfford/Integer.lean#L81) · [Doubling recurrence](ReverseLittlewoodOfford/Integer.lean#L108) · [`integer_parameters`](ReverseLittlewoodOfford/Integer.lean#L156) |
| [Lemma 5.2](main.tex#L849) | For every eligible integer family, take $K=\max_i\lvert\lambda_i\rvert$ and $\tau=1/(4nK^2)$. On the total-sign-one layer, the normalized error is at most $1/4$, preserving the sign of the nonzero integer $Q$. Global sign reversal handles the total-sign-minus-one layer; all layers with absolute total sign at least three lie strictly outside the disk. Thus no signing lies on the boundary, and the total count is twice the negative count. | [Error bound](ReverseLittlewoodOfford/Rational.lean#L107) · [Layers and sign reversal](ReverseLittlewoodOfford/Rational.lean#L239) · [Exact-maximum formulation](ReverseLittlewoodOfford/Rational.lean#L287) |

Throughout the main theorem, $G(V)$ counts **labeled signings**, with the inclusive norm condition $\le1$. Lean combines a lower bound for every vector family with an upper bound supplied by an extremal witness, then normalizes by $2^n$. The same witness has rational coordinates, avoids the boundary, and has pairwise distinct projective directions.

The remaining conclusions were also verified: $p_1(1)=1$, $p_3(1)=1/4$, $p_n(1)=0$ for positive even $n$, and $p_n(1)^{1/n}\to1/\sqrt2$ along odd $n$. [Count definition](ReverseLittlewoodOfford/Plane.lean#L16) · [Combining the bounds](ReverseLittlewoodOfford/Main.lean#L9) · [Rational perturbation](ReverseLittlewoodOfford/Attainment.lean#L48) · [One vector](ReverseLittlewoodOfford/Plane.lean#L79) · [Three vectors](ReverseLittlewoodOfford/Three.lean#L113) · [Positive even sizes](ReverseLittlewoodOfford/Plane.lean#L133) · [Odd-subsequence limit](ReverseLittlewoodOfford/Main.lean#L60)

## Local differences between the manuscript and the formal proof

- **Kernel integration and convexity.** The manuscript derives the weighted bound by integration by parts. Lean integrates over the superlevel sets of the kernel, requiring only continuity in addition to the other kernel conditions and thereby implying the manuscript's $C^1$ formulation. The manuscript establishes convexity using the second derivative and continuity at the endpoints; Lean proves convexity directly on the closed interval and separately verifies the interior derivative formula. [Manuscript kernel estimate](main.tex#L353) · [Layer-cake integration](ReverseLittlewoodOfford/Kernel.lean#L10) · [Convexity proof](ReverseLittlewoodOfford/Geometry.lean#L24)
- **Empty classes and counting multiplicity.** The manuscript adds a zero-weight sign to an empty class. Lean extends each class to a full $m$-dimensional cube, assigning zero weight to coordinates outside that class. The map `shuffle` is a bijection, and each actual choice has exactly $2^m$ representations. Canceling this common factor yields the same lower bound. [Manuscript treatment](main.tex#L642) · [Bijection and counting](ReverseLittlewoodOfford/Counting.lean#L11)
- **Scale of the rational witness.** Lemma 5.2 holds for the maximum $K$ specified in the manuscript. When constructing the witness for the main theorem, Lean invokes the more general formulation that accepts an upper bound and takes $K=\sum_i\lvert\lambda_i\rvert$. This may change the coordinates of the witness but preserves the required error bound, exact count, and boundary exclusion. [Manuscript construction](main.tex#L849) · [Lean scale choice](ReverseLittlewoodOfford/Attainment.lean#L100)
- **Lower bound for three vectors.** The manuscript obtains a successful signing by taking $m=1$ in Proposition 4.2. Lean proves this step independently using the vanishing Gram determinant of three planar vectors. Both proofs then use global sign reversal to obtain at least two successful signings and an equilateral configuration to attain equality. [End of the manuscript](main.tex#L967) · [Lean proof for three vectors](ReverseLittlewoodOfford/Three.lean#L25)

## Machine verification and reproducibility

The following records the verification performed on 2026-12-03.

| Check | Result |
|---|---|
| Toolchain and build | Lean 4.19.0 (`6caaee842e94`) and mathlib v4.19.0 (`c44e0c8ee63ca166450922a373c7409c5d26b00b`). The locked commits of nine dependencies were checked. After comparing all 28 verification inputs file by file, the project was built from source in a fresh temporary directory using the dependency cache. |
| Full project checks | `lake build` succeeded. All 20 component modules and the top-level module passed individual checks with `-DwarningAsError=true`. Checks of 39 library interfaces and 119 project declarations passed. |
| Transitive axiom audit | `Audit.lean` successfully audited 281 project mathematical declarations and their dependencies. The allowlist was `propext`, `Classical.choice`, and `Quot.sound`. No dependency on `sorryAx` or on axioms outside the allowlist was found. The three supplementary statements in the appendix also passed individual type and axiom checks. |
| Internal TeX references | Excluding comments, all 29 active labels were unique and all 45 occurrences of `\ref` or `\eqref` resolved. |

The combined SHA-256 digest of the 28 Lean source files, configuration files, and verification scripts is `cf74fb464973d766184fa1049eeaaa82ed069a7a0e7b8f0cbd40957e7b1cc100`.

With the pinned toolchain available, run the following from the project root to reproduce the project checks:

```bash
lake exe cache get
bash scripts/check.sh
```

The audit procedure is defined in [scripts/check.sh](scripts/check.sh) and [scripts/Audit.lean](scripts/Audit.lean). The supplementary statements below can be checked separately. The results recorded here describe the verification session; the local build log is not required to reproduce the checks.

<details>
<summary>Appendix: Reproducible Lean checks for the preliminaries</summary>

Save the following code in a temporary Lean file and run `lake env lean -DwarningAsError=true PATH_TO_FILE.lean` from the project root. The three declarations verify the probability form of Harris's inequality, the general perfect-matching form of Hall's theorem, and the invariance of the count under the combined planar transformations.

```lean
import ReverseLittlewoodOfford
open ReverseLittlewoodOfford
namespace PaperRecheck

theorem harrisProbability {k : ℕ} (C D : Finset (Signing k))
    (hc : IsUpperSet (C : Set (Signing k))) (hd : IsUpperSet (D : Set (Signing k))) :
    uniformProbability C * uniformProbability D ≤ uniformProbability (C ∩ D) := by
  have h : (C.card : ℝ) * D.card ≤ (2 : ℝ)^k * (C ∩ D).card := by
    exact_mod_cast harris_cube C D hc hd
  have hp : (0 : ℝ) < 2^k := by positivity
  simp only [uniformProbability, cube_card, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hp hp) hp]
  nlinarith only [mul_le_mul_of_nonneg_right h hp.le]

open Classical in
theorem hallPerfect {X Y : Type*} [Fintype X] [Fintype Y]
    (r : X → Y → Prop) (same : Fintype.card X = Fintype.card Y)
    (hall : ∀ S : Finset X, S.card ≤ (Finset.univ.filter (fun y => ∃ x ∈ S, r x y)).card) :
    ∃ e : X ≃ Y, ∀ x, r x (e x) := by
  classical
  obtain ⟨f, hf, hrel⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf,same⟩),hrel⟩

theorem simultaneousInvariance {n : ℕ} (V W : UnitFamily n) (p : Equiv.Perm (Fin n))
    (b : Signing n) (u : ℂ) (hu : ‖u‖ = 1)
    (hW : ∀ i, (W i).val = if b i then u*(V (p i)).val else -(u*(V (p i)).val)) :
    count W = count V := by
  let U : UnitFamily n := fun i => ⟨u*(V (p i)).val, by rw [norm_mul,hu,(V (p i)).property,one_mul]⟩
  exact (count_negations U W b hW).trans ((count_rotation (V ∘ p) U u hu (fun _ => rfl)).trans (count_reindex V p))

#print axioms harrisProbability
#print axioms hallPerfect
#print axioms simultaneousInvariance
end PaperRecheck
```

</details>
