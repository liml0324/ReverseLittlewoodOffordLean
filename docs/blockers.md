# Dependency closure

All mathematical dependencies of the manuscript have Lean proofs. The final run and trust assumptions are recorded in [STATUS.md](../STATUS.md).

| Former obligation | Resolution |
|---|---|
| Start from arbitrary vectors, including tied axes | `reduce_to_minimal_angles` constructs the optimal cyclic pairing and preserves the original indexed count. |
| Prefix and suffix estimates for every kernel | `length_and_weighted_bounds` includes the reflected image and both lengths. `selected_integral` handles shared endpoints. |
| Geometry of all paired sums and chord subfamilies | `support_integral_distance`, `location`, `location_convex_hull` and `subfamily_displacement` prove the asserted results for both vertical signs. |
| Count the signings when a class is empty or a chord is zero | `matching_partition` gives a whole-cube equivalence, `paired_lower` cancels the uniform multiplicity, and `paired_injection_bound` reads labels from endpoint signs. |
| Uniform integer construction and quantitative rational realization | `integer_parameters` and `rational_realization` quantify over the manuscript's full ranges. Reversal transfers the count to the opposite layer. |
| Strict comparisons, distinct directions, exact values and rate | `strict_comparisons_open`, `main_theorem`, the three exceptional-value theorems, and `odd_probability_limit` close the remaining dependencies. |

The Windows checkout was verified with the pinned Linux toolchain under WSL. A Linux-filesystem mirror shortened proof iteration. Both use the same Lake manifest.
