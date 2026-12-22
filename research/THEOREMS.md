# Formal statements

All names below live under `Census`. The development uses the Lean 4.19.0 standard library. The main entry points are [Census.lean](../lean/Census.lean) and [Audit.lean](../lean/Audit.lean).

## What the variables mean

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
