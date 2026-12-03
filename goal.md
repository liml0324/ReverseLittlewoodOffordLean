# Formalization goal

The source is the supplied root-level `main.tex`, “The exact planar reverse Littlewood–Offord probability at radius one”, Sections 1–4. This checkout initially had no Git commit or `source/` directory. The TeX SHA-256 is `9d4250d2f992d0ceef39afd00601e0e8f4cb78db35b4688d369481d9623377b2`. The companion `main.pdf` SHA-256 is `acc392b2aede919c1091a2e0f5c53fd512a1f42e5e8e75fa996cb4e2a8f1916b`.

Prove the minimum closed-unit-disk count for indexed planar unit vectors at odd sizes (2m+1) for (m ≥ 2), the normalized probability, rational attainment with strict separation from the boundary, attainment with distinct projective directions, the exceptional values at one, three and positive even sizes, and the odd-subsequence root limit.

The scope includes all eight numbered statements and their full hypotheses and dependencies, including the arbitrary-input anchor reduction, the general kernel and reflected inequalities, whole-cube matching and quantitative realization for an arbitrary eligible integer list. The historical results in the introduction serve only as context. See `paper_mapping.md` for individual obligations.

Completion requires faithful formal statements and proofs throughout both chains, fresh source elaboration, a passing default build and a transitive axiom audit on every target. The permitted standard assumptions are `propext`, `Classical.choice`, and `Quot.sound`. Each paper-to-Lean correspondence must be reviewed, including boundary and degenerate cases.

The completed correspondence and the verification evidence for this revision are recorded in [paper_mapping.md](paper_mapping.md) and [STATUS.md](STATUS.md).
