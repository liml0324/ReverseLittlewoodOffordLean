# Verification status

The formalization covers Sections 1–4 of the manuscript. All eight numbered results, the additional exact values, distinct-direction attainment and the odd-index limit passed the verification below. [paper_mapping.md](paper_mapping.md) links each result and its supporting claims to their Lean declarations.

## Checked revision

The paper is identified by the TeX and PDF SHA-256 digests in [goal.md](goal.md). The checkout initially had no Git commit. The SHA-256 digest of the proof sources, build configuration, dependency lock and verification scripts is `cf74fb464973d766184fa1049eeaaa82ed069a7a0e7b8f0cbd40957e7b1cc100`. To reproduce it, sort the 28 relative paths lexicographically using forward slashes. For each path, hash its UTF-8 name, a NUL byte, its file contents with CRLF normalized to LF, and a NUL byte, in that order. The path set comprises `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, the top-level Lean module, all files in `ReverseLittlewoodOfford/*.lean`, and the four files in `scripts/`.

Lean 4.19.0 (commit `6caaee842e94`) and mathlib v4.19.0 (commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`) are pinned. Lake locks the transitive package revisions in [lake-manifest.json](lake-manifest.json).

## Reproduce the checks

From the project root, with the pinned Lean toolchain available, run

```bash
lake exe cache get
bash scripts/check.sh
```

The first command provisions mathlib artifacts for a new checkout. [check.sh](scripts/check.sh) runs these checks.

1. `lake build` builds the default library, including every one of the 20 component modules.
2. `lake env lean -DwarningAsError=true FILE` elaborates all 20 component sources and the top-level import directly from source.
3. `lake env lean scripts/LibraryTypes.lean` checks 39 reusable library interfaces. Their output is saved in [docs/library-types.txt](docs/library-types.txt). The command `lake env lean scripts/Targets.lean` checks 119 fully qualified project declarations, including all eight numbered results.
4. `lake env lean scripts/Audit.lean` runs Lean's `collectAxioms` on every mathematical declaration from the imported project modules, including private declarations, and fails on any dependency outside the allowlist.

## Verification result

On 2026-12-03 the final workflow returned exit status 0 both in the shared checkout and in the Linux build mirror. A byte-for-byte comparison of all 28 proof, build and verification files passed. The shared checkout's final default build also returned exit status 0. Its full local output and the complete checking transcript are available in `.lake/paper-final-build.log` and `.lake/paper-verification.log`. The transitive audit reported `Audited 281 mathematical roots with their transitive dependencies.` The only permitted axioms are propositional extensionality (`propext`), classical choice (`Classical.choice`) and quotient soundness (`Quot.sound`). These proofs use Lean's kernel and the locked Lean/mathlib imports. Every target passed without `sorryAx`, a project axiom, or native-evaluation certification. The audit excludes generated internal compiler artifacts as starting declarations and still follows every dependency referenced by a mathematical root. The concrete finite checks of the five-entry base case use ordinary `decide`.

For every numbered result and for `odd_probability_limit`, the audit returned exactly the set `{propext, Quot.sound, Classical.choice}`.

## Paper correspondence review

| Paper result | Checked interface |
|---|---|
| Theorem 1.1 | `main_theorem` and `odd_minimum` give both count and probability. A single rational witness also has pairwise distinct projective directions and avoids norm one for every signing. |
| Lemma 2.1 | `length_and_weighted_bounds` quantifies over all eligible kernels and includes the reflected set and the suffix. |
| Lemma 2.2 | `location` and `location_segment` give the distance, both coordinate bounds, and the admissibility equivalence. |
| Lemma 2.3 | `subfamily_displacement` permits every subfamily in either weak vertical sign class, including zero weights. |
| Lemma 3.1 | `matching_partition` is an equivalence onto the entire indexed sign cube, with both coordinate order and zero straddling. |
| Proposition 3.2 | `paired_lower` gives the bound for admissible paired signings. `universal_lower` begins with an arbitrary original family, for every m ≥ 1. |
| Lemma 4.1 | `integer_parameters` supplies the integer list for every odd n ≥ 5, with nonvanishing and an exact count on the total-sign-one layer. |
| Lemma 4.2 | `rational_realization` uses the exact maximum magnitude of every eligible integer list and gives rationality, boundary exclusion and twice the negative count. |

The separate conclusions `probability_one`, `probability_three`, `probability_even` and `odd_probability_limit` are in the same verified inventory. The final correspondence review also checked the manuscript's figure, endpoint and zero-chord conventions, the padded-cube multiplicity, the perturbation neighborhood, and the nearest-multiple-of-π support integral. [docs/blockers.md](docs/blockers.md) records how the former dependencies closed.

