# Formal statements in QUAIL

To check the two proofs side by side, run `lake build` and `lake env lean examples/VerifyQuail.lean`. The [short verification file](../examples/VerifyQuail.lean) prints the full proposition and the axioms used by both proofs. The original `Census` namespace is unchanged. The development uses the Lean 4.19.0 standard library. The main entry points are [Census.lean](../lean/Census.lean) and [Audit.lean](../lean/Audit.lean).

## The tournament proof

The problem is [Cameron et al., Conjecture 4.2](https://doi.org/10.1007/s10801-016-0703-9) at rank two for odd orders `n = 2m+1` with `m ≥ 2`. An arc moves all tokens at the source. `Strong` means a tournament on the first `n` sites with an outgoing arc from every nonempty proper cut. `Two` requires exactly two outputs, both in range and both attained. `Exact` gives existence and a lower bound against all legal competitors.

| Formal step | Location |
|---|---|
| Complete a suffix by prepending one arc per uncovered input, for any number of colors on a finite digraph | [`Tournament.complete_seeds`](../lean/Census/TourCore.lean) |
| A specific rank-two map of exact length `n+1` in every strong tournament | [`Tournament.hard_exists`](../lean/Census/TourLower.lean) |
| The geometry of the circulant and the direct case | [`terminal`](../lean/Census/TourCircle.lean), [`easy_bound`](../lean/Census/TourEasy.lean) |
| Injectively transport solutions to the three abstract graphs | [`transfer`](../lean/Census/TourTransfer.lean) |
| Reduce the infinite proposition to three finite conditions | [`RankTwoMinimum` and `of_routes`](../lean/Census/TourCases.lean) |
| Two separate proofs from different schedules | [`rank_two_minimum` and `local_minimum`](../lean/Census/RankTwo.lean) |
| Count all legal suffixes by length, prove no omissions in the lists and determine the induced maps | [`Count.tally_eq`, `volume_eq` and `effects`](../lean/Census/TourCount.lean), [generated proof](../data/goals/CountRoutes.lean) |

To see the quantifiers without shorthand read [the input](../examples/goals/RankTwo.lean) alongside [the output](../data/goals/RankTwoReplay.lean). The goal for a single target, `Tournament.Routes`, promises a legal word of length at most `n+1`. Its specification does not require the shortest individual word.

## Prefixes and arbitrary digraphs

In [`Tournament.Continuation`](../lean/Census/Continuation.lean), `Same` compares which required labels each suffix still supplies at each site. All suffixes missing a required output are merged. `Agree` quantifies over all legal prefixes. `Tested` imposes a length bound. `merge` proves safety for any finite graph. `coarsest` proves the converse for two-valued goals under a rank-two realization bound. `necessary` forces the distinguishing horizon to be at least the cost of a hardest target. [The resulting theorem](../data/goals/Horizon.lean) gives an optimal horizon of `n+1` on the odd circulant from order five.

[`Directed.Optimum`](../lean/Census/Directed.lean) is a separate definition for arbitrary arc lists. A proof supplies a word of minimum length and the cardinality of an exhaustive duplicate-free list of all shortest words. `Directed.receipt` checks a backward recurrence and a forward action. `Directed.exclude` certifies an inductive set excluding the requested vector. The [generated graph proofs](../data/goals) include examples of both outcomes. The arbitrary-rank formula for the horizon, exact state counts and frequencies of exceptional configurations have written proofs in the paper.

## One specified cycle map

The [map spectrum](../lean/Census/MapSpectrum.lean) gives all possible letter-count vectors for each nonconstant map realized by a nonempty word. For base counts $c$ and rank $r$, either $d\ge c$ on the same support or $d\ge c+r\mathbf 1$. The proof [extracts blocks](../lean/Census/MapBlocks.lean), [routes the least lift](../lean/Census/MapRoute.lean) and [charges each representative](../lean/Census/Charge.lean). [Constant maps](../lean/Census/MapConstant.lean) have minima $n-1$ and $n$. [`MapCost.maximum`](../lean/Census/MapMaximum.lean) proves both the upper bound and attainment of $r(2n-r-1)$ for $2\le r<n$.

`MapCost.Best` compares an actual table against all nonempty realizing words with the requested alphabet constraint. The [table checker](../lean/Census/MapCost.lean) and [exclusion theorems](../lean/Census/MapReject.lean) prove individual cases. The paper presents the common-shift formula directly from the table. The general Lean existence proof starts from a realizing word.

## Profile variables

- The alphabet and states are `0, …, n-1`. Words are lists of natural numbers read from left to right. `Full n w` is the equivalence between membership in the word and being less than `n`. It enforces both coverage and the upper bound.
- `Rank n f r` exhibits a duplicate-free list of length `r` representing exactly the image on the first `n` inputs. The functions are total on natural numbers. Theorems about states explicitly restrict inputs to that finite domain.
- `Profile n f a q` gives the fixed-point count at **every positive iterate**. With $q\mid k$ the count is $aq$, otherwise zero. `Shows n r s w` compares the word to an arbitrary sequence `s` on those same indices.
- `UniversalLength n r m` quantifies over each realizable sequence first, then asks for a full word at length `m`. Different sequences allow different words. `m` is common to all of them.

## Navigating the proof

| Paper result or dependency | Source and entry points |
|---|---|
| Action and multiplication conventions | [Basic](../lean/Census/Basic.lean) |
| Count cycles and establish a common period | [Orbits](../lean/Census/Orbits.lean), [Uniform](../lean/Census/Uniform.lean) `uniform`, [Spectrum](../lean/Census/Spectrum.lean) `necessary` |
| Cut construction and padding | [Word](../lean/Census/Word.lean), [Cut](../lean/Census/Cut.lean), [Realization](../lean/Census/Realization.lean) `construction` |
| A cost lower bound for fixed points | [Lower](../lean/Census/Lower.lean) `lower_bound` |
| Wójcik’s questions | [Questions](../lean/Census/Questions.lean) `p4`, `p5` |
| Arithmetic tickets for cut words | [Guard](../lean/Census/Guard.lean) `Ticket.sound`, `Ticket.batch` |
| Disjoint trajectories, anchored periodic points and windows | [Representatives](../lean/Census/Representatives.lean) `tracks`, [Anchors](../lean/Census/Anchors.lean) `anchors`, [Windows](../lean/Census/Windows.lean) `window_bound` |
| Attain the bound | [Route](../lean/Census/Route.lean) `route`, [Balanced](../lean/Census/Balanced.lean) `Balanced.profile` |
| Theorem 2 | [Sharp](../lean/Census/Sharp.lean) `individual_lower`, `individual_upper`, `sharp` |
| Proposition 6 | [Gap](../lean/Census/Gap.lean) `cut_gap` |
| Exact budget, distinguishing codes | [Quota](../lean/Census/Quota.lean) `quota_iff`, `spectrum_at`, `returns_injective` |
| Theorem 8 | [ProbeWords](../lean/Census/ProbeWords.lean) `Probe.minimum_test`, `Probe.example_plan` |
| Theorem 9 and its global consequence | [Cell](../lean/Census/Cell.lean) `real_iff`, [Joint](../lean/Census/Joint.lean) `joint_iff`, `hole` |
| Literal word receipts | [Receipt](../lean/Census/Receipt.lean) `verify_word`, `verify_optimal`, `first_improvement` |
| Proposition 10 | [Catalogue](../lean/Census/Catalogue.lean) `Catalogue.certify`, `Catalogue.controls` |
| Periodic deadlines | [Deadline](../lean/Census/Deadline.lean) `Deadline.all_rounders`, `Deadline.signature_iff`, `Deadline.shared_iff`, `Deadline.census_counts` |

The earlier proof of P4 and P5 through the cut construction remains available. The sharper result is proved separately. The lower bound needs just the value at iterate $q$ once $a,q$ are given. It does not infer a whole profile from a lone positive count. The literal verifier checks all earlier returns as well.

## Probe theorem

For a fixed budget let $Q_q$ be the number of admissible positive multiplicities of period $q$. Count the high periods with $2q>r$ and $Q_q\ge1$, and the middle periods with $2q\le r<3q$ and $Q_q\ge2$. Call these counts $h,j$. At $r\ge7$ the minimum fixed query count is $\max(0,h+j-1)$.

[Probes](../lean/Census/Probes.lean) defines separation on codes. [ProbeQuota](../lean/Census/ProbeQuota.lean) proves that either every high period occurs or no smaller period occurs. [ProbeLower](../lean/Census/ProbeLower.lean) proves necessity. [ProbeChoice](../lean/Census/ProbeChoice.lean) and [ProbePairs](../lean/Census/ProbePairs.lean) supply the omitted index and the two retained multiples. [ProbePlan](../lean/Census/ProbePlan.lean) proves that the resulting list separates all affordable codes. Finally [ProbeWords](../lean/Census/ProbeWords.lean) proves equivalence with identification among **all attainable sequences**.

The queries are simultaneous, count equally and have indices from 1 to $r$. The result says nothing about the runtime of an implementation or the minimum for adaptive queries. The Python routine uses exhaustive subset search at smaller ranks.

## Trust and scope

The standard allowlist consists of `propext`, `Classical.choice` and `Quot.sound`. See the [Lean reference on axioms](https://lean-lang.org/theorem_proving_in_lean4/Axioms-and-Computation/). The build uses no project-specific axioms, placeholders or native-decision shortcuts. Generated receipts reduce Boolean tests by `decide`. The archive reports the actual dependencies of every inspected declaration.

Theorems apply to their formal definitions. Source review is still needed for correspondence with the paper. The general coverage observation, the asymptotic loss analysis and the capacity refinement in the paper have written mathematical arguments. They are outside the Lean development. The joint theorem starts after observation cells and proved equality blocks have been formed. New applications must justify those inputs. The audit does not certify external model behavior, authorship, timestamps, publication priority, the Python runtime or empirical performance.
