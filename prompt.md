# Paper formalization task

Formalize **“The exact planar reverse Littlewood–Offord probability at radius one”** using Lean 4 and mathlib.

Use the rewritten manuscript in `source/` as the authoritative mathematical source, with `main.tex` as the source text and `main.pdf` as the rendered reference when available. Record the manuscript version used. The current paper has Sections 1–4 and no appendices.

The final scope includes every mathematical result proved in these sections, all substantive unnumbered conclusions, and every dependency required to establish them. Historical results and conjectures mentioned only for context in the Introduction are not additional formalization targets. External results actually used in a proof must be discharged by verified library theorems or by complete Lean proofs.

Use `goal.md` to record this paper-specific scope and its completion criteria. An inventory, project scaffold, conditional theorem, completed proof component, or blocker report is not completion of the task.

## 1. Mathematical target and fixed scope

For an indexed family \(V=(v_1,\ldots,v_n)\) of unit vectors in the Euclidean plane, the paper defines
\[
G(V)=\#\left\{\varepsilon\in\{-1,1\}^n:
\left\|\sum_{i=1}^n\varepsilon_i v_i\right\|_2\le1\right\},
\qquad
p_n(1)=2^{-n}\min_V G(V).
\]

The main theorem states that, for every \(n=2m+1\) with \(m\ge2\),
\[
\min_V G(V)=2^{m-1},
\qquad
p_n(1)=\frac{1}{2^{m+2}}=2^{-(n+3)/2}.
\]
The minimum is attained by rational unit vectors for which **every** signed sum has norm different from one.

The following numbered results are mandatory targets. Preserve their full statements, including parameter ranges and all conclusions.

| Paper result | TeX label | Required content |
|---|---|---|
| Theorem 1.1 | `thm:main` | Exact minimum count and probability; rational attainment; absence of boundary signed sums. |
| Lemma 2.1 | `lem:prefix` | Prefix and suffix paired-length bounds; the weighted integral inequality for every eligible nonnegative nonincreasing \(C^1\) kernel; the reflected version. |
| Lemma 2.2 | `lem:location` | Location of every paired sum within distance one of the anchor segment; coordinate bounds; exact admissibility criterion. |
| Lemma 2.3 | `lem:subfamily` | The vertical-weight and horizontal-displacement inequalities for every subfamily within either vertical-sign class. |
| Lemma 3.1 | `lem:matching` | A partition of the entire sign cube into coordinatewise comparable pairs whose weighted sums straddle zero. |
| Proposition 3.2 | `prop:lower` | At least half of all paired signings are admissible; the universal count bound for \(n=2m+1\), \(m\ge1\). |
| Lemma 4.1 | `lem:integer` | Integer parameters with no zero quadratic values on the total-sign-one layer and the exact number of negative signings. |
| Lemma 4.2 | `lem:rational` | The quantitative rational realization for every integer list satisfying its hypotheses; exact count transfer; exclusion of all boundary signed sums. |

The scope also includes:

- Existence of the minimum defining \(p_n(1)\), and the interpretation of the normalized count as uniform independent-sign probability.
- The invariances, reductions, geometric identities, correlation inequality, counting arguments, and perturbation statements needed by the numbered results.
- Attainment of the same minimum by pairwise distinct rational directions.
- The remaining exact values
  \[
  p_1(1)=1,\qquad p_3(1)=\frac14,\qquad p_n(1)=0
  \quad\text{for positive even }n.
  \]
- The odd-subsequence limit
  \[
  \lim_{\substack{n\to\infty\\n\text{ odd}}}p_n(1)^{1/n}
  =\frac1{\sqrt2}.
  \]

Assign stable mapping identifiers to unnumbered obligations. A different proof organization is permitted, but every in-scope statement must retain a faithful formal counterpart.

## 2. Existing project, initialization, and correspondence

Inspect the existing project before changing it. Continue from any existing code, `paper_mapping.md`, `STATUS.md`, `docs/blockers.md`, approved interfaces, and verified checking workflow. Do not assume that initialization or any proof component is already complete.

If infrastructure is missing, initialize it once, pin compatible Lean and mathlib versions, and record the working build and checking commands. Retain existing locked versions and usable caches unless a concrete incompatibility requires a documented change. Record actual environmental limitations; do not inherit unrelated blockers from another formalization project.

Maintain `paper_mapping.md` with, for each obligation:

- Paper number, TeX label, or stable identifier for an unnumbered claim.
- Complete mathematical statement, including quantifiers and hypotheses.
- Lean declaration name and source module.
- Prerequisites and downstream uses.
- Reusable library declarations, with their actual checked types.
- Missing foundations, encoding differences, current status, and verification evidence.

Do not repeat completed inventories, source checks, or proof work without a concrete reason. Update the affected entries when the manuscript or formal statements change.

## 3. Definitions and semantic fidelity

Establish and review definitions and theorem statements before proving them. Keep approved mathematical statements fixed during proof work. Any change of representation must preserve the original meaning, with explicit equivalence results where needed.

In particular:

- Use the **Euclidean** plane. Establish the coordinate identity
  \[
  \|(x,y)\|_2^2=x^2+y^2
  \]
  for the chosen representation. Ensure that the ambient norm agrees with the paper.
- Represent vector families as indexed families that allow repeated and antipodal vectors. Count signings separately even when vectors or resulting sums coincide.
- Use the closed-disk condition \(\|S\|_2\le1\) in the definition of success. The strict comparisons in the extremal construction must be proved in addition to this definition.
- Justify attainment of the minimum. The finite integer-valued range of \(G\) provides a route that does not require continuity of \(G\). If using an infimum or another equivalent definition, prove its equivalence to the paper’s minimum.
- Make all coercions, integer divisions, natural-number subtractions, reciprocals, and exponents explicit. Reindexing odd sizes is allowed, provided equivalence with the paper’s formulas and parameter ranges is proved.
- Preserve the finite uniform-sign interpretation. A counting-based development is sufficient; any introduced probability representation must be connected to that count.
- Define every mathematical object and convention before using it in a formal interface.

## 4. Complete the geometric lower-bound chain

Formalize the reduction from an **arbitrary** indexed family of planar unit vectors to the minimum-cost anchor pairing. This includes reindexing, individual vector negation, common rotation, cyclic ordering, selection of a minimizing anchor, and the passage back to signings of the original family.

Proving results only for a pre-sorted angular configuration or a structure whose fields assume the required geometric bounds does not close this chain. Prove that every original input supplies the required configuration and hypotheses.

Handle all degeneracies covered by the paper: repeated directions, tied angles, zero-length intervals, zero chords, coincident directions, and zero vertical weights. The closing angle \(\pi\) is a copy of the anchor axis, not an additional vector. Treat shared interval endpoints correctly in length and integral arguments.

Prove the full statements of Lemmas 2.1–2.3, including:

- Both prefix and suffix inequalities and the general weighted integral bound.
- The signed-chord integral representation.
- The support-integral calculation and the location of paired sums.
- The properties of
  \[
  f(b)=1-\sqrt{1-b^2}
  \]
  on its stated domain, including endpoints.
- The admissibility equivalence under the previously proved location bounds.
- The displacement inequality for every subfamily in either vertical-sign class.

Do not replace a universally quantified lemma by only the special cases needed later.

## 5. Complete the matching and counting chain

Prove Lemma 3.1 as a partition of the **entire** finite sign cube into comparable pairs. Include zero weights and zero weighted sums. Formalize the tie-breaking construction or a verified alternative with the same conclusions.

Close the dependencies on Harris’s inequality and Hall’s theorem. Verify the actual hypotheses of any imported theorem, and prove the specific Hall condition used in the paper.

Preserve the coordinate conventions:
\[
d_j=(-a_j,b_j)\quad(j\in P),\qquad
d_j=(-a_j,-b_j)\quad(j\in N).
\]
These conventions must support the four-combination formulas and their signs.

Formalize the convexity argument establishing that at least two of the four indexed combinations are admissible. Coordinate coincidences must not collapse the combinatorial count.

Handle empty classes explicitly. Since Lemma 3.1 assumes a nonempty coordinate set, either formalize the auxiliary zero-weight sign and remove its uniform duplication, or prove an equivalent separate argument.

Finally, prove that the blocks partition the paired signings and that choosing a successful anchor sign gives an injective map into complete indexed signings. Close the invariance argument returning to the original vectors, including zero-chord cases.

## 6. Complete the extremal-construction chain

Define the total-sign-one layer and quadratic expression exactly:
\[
\mathcal L_n=
\left\{\varepsilon\in\{-1,1\}^n:
\sum_i\varepsilon_i=1\right\},
\qquad
Q_\lambda(\varepsilon)=
\left(\sum_i\varepsilon_i\lambda_i\right)^2
-\sum_i\varepsilon_i\lambda_i^2.
\]

Prove the exact five-entry base case \((-4,-3,0,3,4)\), including the negative-signing count and absence of zeros. Kernel-checked finite computation is permitted for this necessary base case.

Prove the repeated-pair extension uniformly for all required sizes. When the appended signs agree, the old signing need not have total sign one; the moment bounds in those cases must hold for arbitrary old signs. Establish the exact doubling count and preservation of nonvanishing.

Prove Lemma 4.2 in its full stated generality, including the parameter choice
\[
K=\max_i|\lambda_i|\ge1,\qquad
\tau=\frac1{4nK^2},
\]
and the rational parametrization
\[
v_i=
\left(
\frac{1-\tau^2\lambda_i^2}{1+\tau^2\lambda_i^2},
\frac{2\tau\lambda_i}{1+\tau^2\lambda_i^2}
\right).
\]

Verify rationality, denominator positivity, unit norm, the quantitative error bound, and all total-sign cases. The factor of two comes from the norm-preserving negation bijection between total-sign \(1\) and total-sign \(-1\); do not assume that \(Q_\lambda\) itself changes sign under negation.

Complete the finite perturbation argument giving distinct rational directions while preserving every strict norm comparison. Make the meaning of distinct directions explicit, including distinction modulo sign.

Assemble the exact minimum and probability, then prove the remaining small-size and even-size values and the odd-subsequence limit. Finite experiments at additional values of \(n\) do not replace the uniform proofs.

## 7. Proof development and dependency closure

Advance the proof chains according to the dependency graph. After completing and verifying one node, continue to the next. The lower-bound and extremal-construction chains may be developed in parallel with consistent shared definitions.

Use actual Lean errors and goal states to guide iteration. Inspect library declarations and their full types instead of inferring applicability from names. Verified library results may close dependencies when their hypotheses and conclusions match.

Do not add undeclared assumptions, weaken conclusions, restrict input families, or change definitions to complete an original theorem. Do not introduce admissions or unproved axioms into the verified library. A cited external result, an assumed structure field, or a conditional theorem remains incomplete until its required dependency is discharged.

Mathematically equivalent auxiliary lemmas and proof reorganizations are allowed. Record their correspondence to the paper and prove any required bridges.

For genuine ambiguities or missing foundations, record the exact location, mathematical issue, missing interface, and attempted methods. Continue independent work where possible. Separate implementation obstacles from issues requiring the author’s mathematical judgment.

## 8. Verification, durable state, and completion

Include every required module in the default build and every target declaration in the verification inventory. Run fresh source elaboration and a transitive dependency and axiom audit using the project’s verified workflow.

Report the build commands, source revision, declaration checks, and axiom checks actually executed. Document the accepted standard Lean/mathlib trust assumptions. Ensure that no target’s dependency closure contains `sorryAx`, an unproved project axiom, or another unapproved trust mechanism. External calculations may help discover proofs, but their mathematical conclusions must be justified within the declared verification workflow.

After each completed proof chain, update `paper_mapping.md`, `STATUS.md`, and `docs/blockers.md` with actual evidence and remaining dependencies. Distinguish inventoried statements, implemented definitions, conditional results, and fully verified results. Measure progress by closed mathematical dependencies rather than helper-lemma counts.

Mark the full goal complete only after:

1. Every in-scope statement has a faithful formal counterpart.
2. Both main proof chains and all required dependencies are closed.
3. Rational attainment, exclusion of boundary sums, distinct-direction attainment, the remaining exact values, and the asymptotic limit are proved.
4. The complete default build, fresh elaboration, and transitive audits succeed.
5. A final paper-to-Lean correspondence review finds no missing hypotheses, weakened conclusions, or omitted obligations.

At resource limits or user-dependent blockers, accurately record incompleteness, the current verified state, and the conditions for continuing. A handoff or milestone is not completion.

Use English in all project files and tool-facing work; use Chinese only in direct conversation with the user.