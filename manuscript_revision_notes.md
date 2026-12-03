# Suggested revisions to the manuscript

The comparison with the Lean proofs suggests two editorial changes. The first simplifies the proof of Lemma 3.1. The second clarifies which facts about the gap function follow from differentiation. Both replacement passages below are ready to paste into the TeX source.

## 1. Simplify the tie-breaking rule in Lemma 3.1

Replace the first paragraph of the proof, from the definition of \(H\) through the equality of the two cardinalities. [Manuscript, lines 511–517](main.tex#L511)

~~~tex
Let \(H\) consist of the signings with \(W(\sigma)>0\), together with
those for which \(W(\sigma)=0\) and \(\sigma_k=+1\).
Since \(W\) is nondecreasing in each coordinate, \(H\) is increasing.
Negation exchanges \(H\) with its complement \(L\), so
\(|H|=|L|=2^{k-1}\).
~~~

The last coordinate recovers the manuscript's original partition exactly. Its binary weight \(2^{k-1}\) exceeds the sum \(2^{k-1}-1\) of all earlier weights, so the sign of the auxiliary sum is always \(\sigma_k\). When all weights \(b_i\) vanish, the rule simply splits the cube by its last coordinate. The Harris and Hall arguments then apply as written. [Lean matching proof](ReverseLittlewoodOfford/Matching.lean#L108)

## 2. Clarify the convexity argument after equation (2.4)

Replace the three lines immediately following the definition of the gap function \(f\). [Manuscript, lines 294–296](main.tex#L294)

~~~tex
By definition, \(f\) is even and \(f(0)=0\). For \(|b|<1\),
\(f''(b)=(1-b^2)^{-3/2}>0\), so \(f\) is convex on \((-1,1)\).
Continuity extends convexity to \([-1,1]\). Since \(f\) is even and
convex, it is nondecreasing on \([0,1]\).
~~~

This gives the endpoint justification where the reader needs it. Later estimates can evaluate \(f(2t_i)\) at \(2t_i=1\). Lean proves convexity on the closed interval directly and verifies the same second derivative on the open interval. [Later edge estimate](main.tex#L633) · [Closed-interval convexity](ReverseLittlewoodOfford/Geometry.lean#L26) · [Second derivative](ReverseLittlewoodOfford/GapDeriv.lean#L21)

## Passages to retain

- **Kernel integral in Lemma 2.1.** Keep the integration-by-parts display. It shows exactly where the prefix bound enters. Both \(k(s)\) and \(-k'(t)\) are nonnegative, so \(F(t)\le t/2\) bounds both terms in the displayed identity. The cosine and sine kernels used later satisfy the stated \(C^1\) hypothesis. Lean's superlevel-set argument also covers continuous nonincreasing kernels, and its paper-facing theorem recovers the stated bound for both \(E\) and its reflection. [Manuscript proof](main.tex#L261) · [Lean statement](ReverseLittlewoodOfford/Prefix.lean#L233)
- **Empty class before Proposition 3.2.** Keep the single auxiliary sign of weight zero. Its two values leave the paired sum unchanged, so every original signing occurs twice with the same admissibility. This explains in one step why the admissible proportion is preserved. Lean extends both classes to the full \(m\)-cube. For each real coordinate, one copy supplies its sign and the other is free, giving exactly \(2^m\) representations per signing. The single-sign argument is shorter for the reader. [Manuscript construction](main.tex#L566) · [Use in the final count](main.tex#L665) · [Lean counting equivalence](ReverseLittlewoodOfford/Counting.lean#L11)
