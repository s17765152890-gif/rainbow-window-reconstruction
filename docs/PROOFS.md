# Proof index and verification boundaries

The numbers below refer to version 1.0.0 of the [research note](../paper/manuscript.pdf). The Lean declarations are in namespace `RainbowWindow`. [modules.txt](../lean/modules.txt) gives the complete import order. It includes supporting work on single-width profiles, finite counting and normalization used by the interval and arc arguments.

## Conventions

- A word is a function from natural numbers to an alphabet. All observations and equivalence relations are restricted to positions below the specified horizon `n`. The unobserved tail contributes no extra realizations.
- `Rainbow a 0 k` supplies an enumeration of the ambient alphabet by `k` distinct positions. This is a witness for the **alphabet size**. It imposes no rainbow prefix on the unknown word. See [RainbowWindow](../lean/RainbowWindow.lean) and `fin_alphabet` in [AlphabetSpectrum](../lean/AlphabetSpectrum.lean).
- [Normalization](../lean/Normalization.lean) defines `Renamed` using one bijection on the ambient alphabet. [OrbitCount](../lean/OrbitCount.lean) proves `renamed_iff_diagram`. Equality of the partitions of the observed positions is therefore exactly the desired global equivalence.
- [FirstCover](../lean/FirstCover.lean) represents infinity by `n+1`. `FirstCovers n A w` specifies the truth of every test using the comparisons `A i ≤ j` and bounds each entry. `JumpShape k n A` adds monotonicity and the minimum finite jump length. The Lean file uses natural indices with hypotheses limiting them to the observed cuts.
- `Frontier k n A` selects the long maximal failures. `Frontier 0 n A` includes short ones. At cutoff zero a jump of length one may give an empty interval, which contributes no depth. All feasible positive arrays have jumps of length at least two. The shift in [IntervalRecords](../lean/IntervalRecords.lean) sends a position `p` to `p+1` for the construction with a dummy symbol.

## Results in Lean

| Paper | Lean source and statement | What is checked |
| --- | --- | --- |
| Theorem 2.1 | [FirstCover](../lean/FirstCover.lean) · `FirstCovers.shape`, `JumpShape.failed`, `JumpShape.record`, `first_cover_iff` | Raw first-cover data are equivalent to the shape checks and a strict depth bound on long failures. |
| Theorem 2.1 | [AlphabetSpectrum](../lean/AlphabetSpectrum.lean) · `first_cover_full_iff`, `alphabet_spectrum` | The same test works with the full frontier. For an array of forward jumps with a finite entry, one maximum depth and one minimum width determine all feasible `k ≥ 2` simultaneously. |
| Theorem 2.1, all jumps absent | [JumpCounting](../lean/JumpCounting.lean) · `infinite_jumps_iff`, `infinite_jump_realizable` | The whole word misses a colour. A constant word suffices at every size, including for horizon zero. |
| Corollary 2.3 | [IntervalDepth](../lean/IntervalDepth.lean) · `all_widths_iff` and [IntervalRecords](../lean/IntervalRecords.lean) · `interval_sufficient` | An antichain of long failures is realizable precisely below depth `k`. [Reservations](../lean/Reservations.lean) supplies the existence of a schedule. |
| Theorem 3.1 and Corollary 3.2 | [CoverRealization](../lean/CoverRealization.lean) · `narrow_realizable_iff`, `cover_realizable_iff` and [CoverThreshold](../lean/CoverThreshold.lean) · `universal_coverage` | Fixed-width feasibility and the range in which every profile occurs. `SparseRuns` counts distinct run starts whose windows cover a point. |
| Theorem 3.4 | [RecordCompletion](../lean/RecordCompletion.lean) · `partial_coverage_iff` and [LabelHulls](../lean/LabelHulls.lean) · `interval_labels_iff` | For ordered maximal long failures and valid positive tests, existence is equivalent to the natural-number constraints in [CutLabels](../lean/CutLabels.lean). Integer solutions can be shifted to be nonnegative. |
| Section 4, all failures | [JumpCounting](../lean/JumpCounting.lean) · `infinite_jump_count` and [ArcCounting](../lean/ArcCounting.lean) · `counts_all_failed` | A sum of Stirling numbers over at most `k−1` blocks, including the empty partition. |
| Lemma 4.2 | [ArcRecords](../lean/ArcRecords.lean) · `full_record_arcs`, `renamed_iff_internal_arcs` | Maximal failures force arcs, other gaps must fit a maximal failure, and internal arcs determine the partition. |
| Theorem 4.3 | [JumpCounting](../lean/JumpCounting.lean) · `JumpShape.slots`, `jump_diagonal`, `jump_permanent`, `jump_rigid_iff` | For a shape-valid array with a positive whole word, slots exist. The diagonal decides feasibility, the permanent equals the number of classes times the square of the boundary factorial, and the cut test includes existence. |
| Theorem 4.3, matching details | [BuildSlots](../lean/BuildSlots.lean) · `slots_exist`, [ArcBoard](../lean/ArcBoard.lean) · `matching_diagonal`, `fixed_interior_iff`, [ArcPermanent](../lean/ArcPermanent.lean) · `Slots.project_multiplicity`, `arc_permanent`, [ArcRigidity](../lean/ArcRigidity.lean) · `all_intervals_rigid_iff` | Ordered lists after forced arcs, the rectangle condition, multiplicities of labelled boundary slots and rigidity of the internal arcs. |

The [Bash](../lean/replay.sh) and [PowerShell](../lean/replay.ps1) scripts check input hashes, compare declared theorems with their axiom queries and inspect the compiler output. See the [reproduction commands](../README.md#reproduce-the-results).

## Written proofs and implementations

The proofs of running times, the sparse set of difference constraints and the counting sweep in Proposition 4.5 are in the paper. The Python implementations are independent of the Lean definitions. The sweep uses two tables indexed by strings of stars and bars, counting each available row even if two deletions merge into one state. Integer operations in the analysis have unit cost. Exact integers grow with input size.

A finite computation checks examples and may find errors in code or in the translation of a theorem to an algorithm. It cannot replace an unbounded proof. The Lean audit checks the formal declarations, without making claims about historical priority or the correctness of prose and software outside those declarations.

## Finite checks

Run `python3 -B algorithms/verify.py` from the project root without Python optimization. The [checker](../algorithms/verify.py) generates restricted-growth strings, one for each position partition, and reads the first positive endpoint directly by taking sets of substrings. At a larger ambient size than the number of blocks, the whole record fails.

| Check | Range | Cases |
| --- | --- | ---: |
| Position partitions | All lengths 0 through 10 | 142,418 |
| Raw arrays | All nondecreasing forward jumps at these lengths, including length-one jumps and infinity | 82,499 |
| Array and size pairs | Every such array with `2 ≤ k ≤ max(2, n+1)` | 791,387 |
| Feasible / rigid pairs | Subsets of the preceding row | 6,158 / 1,994 |
| Independent permanent | Finite first jump and no jump shorter than `k`, including impossible records | 33,549 |
| Fixed-width profiles | Every binary profile for `1 ≤ m ≤ n` over the same sizes | 36,758 |
| Partial records | Same sizes restricted to `k ≤ 5`, `n ≤ k+3`. Assign each interval of length at least `k` a positive, negative or unspecified value. | 239,237 |

The program also checks malformed arrays, conflicting labels, short tests and witness validity. A subset recurrence computes the permanent independently of the sweep. It deletes the forced row and column copies directly, then keeps both sets of boundary slots labelled.
