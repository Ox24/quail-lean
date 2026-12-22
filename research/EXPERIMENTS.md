# Experiments and provenance

All experiments below took place on 22 December 2026. The order matters for interpreting the results. The shortest-path search tested the first construction before the sharp bound was known. The later fitting study used a known construction, and the parallel trials tested coverage against the proved count.

## Order of work

1. The first construction answered P4 and P5 with a universal upper bound. The [deadline pilot protocol](protocol.md) governed the independent example. The three arrays were preserved in [source order](../data/proposals.json).
2. The [search plan](search-plan.md) in commit `822163a` asked whether the first cut word minimizes the length of each class. The graph search had no target counts or sharp cost formula. It found a shorter representative on four states. This design record was kept locally and is not an external preregistration.
3. The sharp formula followed the comparison. The proof work separated the charge to distinct trajectories, the window inequality, the construction that routes every interval, and its orbit calculation. The first counterexample now has a proof of global optimality.
4. The small rule learner was a retrospective experiment. Its 360 hypotheses were designed knowing the first construction. Version-space filtering selected a single rule. The rotation and balanced procedures are deterministic controls. There was no training of a neural network.
5. The quota result led to whole-catalogue verification. The fixed-probe question arose during the analysis of partial evidence. The extra eight-state search and the checks of 406 probe panels were supplementary.
6. Two subsequent sets of parallel model calls tested whether the verifier could distinguish validity from coverage. [Trial one](swarm-plan.md) was specified in `1e7d5ae` with the runner committed in `4915702`. [Trial two](stress-plan.md) was designed after observing trial one and committed in `2a24591` before its new calls.
7. The [fixed-map design](map-plan.md) in `17c5795` recorded the conjectured per-letter costs and full-alphabet premium before the new map sweeps. The fixed-map, goal-file and arbitrary-graph tests use local search and arithmetic tactics unless a recorded reply is explicitly named.
8. The [tournament design](tournament-plan.md) in `8cf6b9e` records the geometric reduction after exploratory small tournaments. The three tasks and runner were committed in `eb56f53`. Three fresh worker calls supplied [these arc indices](../data/routing.replies.json). The design already suggested a four-step plan. The prompts withheld all sequences and choices of extra inputs.
9. The [continuation plan](continuations-plan.md) in `269bef9` recorded the predicted minimum automata, distinguishing lengths and cycle diameters before the new comparisons. The projection had already been used to count puzzle certificates. Subsequent work proved the sharp cycle diameter and the rank-two distinguishing result in Lean.

## New checks in 1.1.0

| Test | Result | Interpretation |
|---|---|---|
| [Routing trial](../data/routing.json) | Three single replies of lengths 4, 4 and 5, all accepted | Each solves one finite task covering a family of orders. No retries or repairs in this trial. |
| [Independent search](../data/goals/RankTwo.lean) | Three shortest suffixes, lengths 4, 4 and 4 | Fixed budget three failed on all three tasks. Four moves with four credits tie five moves with five credits. |
| [Schedule census](../data/goals/CountRoutes.lean) | 4 × 4 × 138 = 2,208 triples, eight action triples | Includes idle moves. Counts apply to the designated arc lists, not to all proofs of the conjecture. |
| [Rank-two expansion](../data/tournaments.json) | 772,656 targets of orders 5, 7, 9, 11 and 13 | All within the bound. Replayed worker endings on the 970 exceptional targets. The local construction used one avoidable move for 10 of 300 and 79 of 2,646 targets at five and seven sites. |
| [Fixed maps](../data/maps.json) | 66,867 maps through order eight, 133,734 lengths, 1,030,146 component minima | An independent search verified the ordinary and full lengths and each individual letter count. Nearest representatives alone underestimated length 25,946 times. |
| [Continuation tests](../data/continuations.json) | 11,673 comparisons, 194 unprojected automata minimized | Includes all 64 loopless three-site graphs and repeats across named families. The three-site fork demonstrates that safe merging can retain redundant states. |
| [Goal archive](../data/goals) | 21 runs with 15 proofs, five refutations, one inconclusive run | Includes both sets of route replies and two bounds on one arithmetic problem. These are selected tests, not a held-out benchmark. |

The three tournament workers were separate read-only Codex CLI processes with one puzzle per call. Each prompt requested an array of arc indices and no tool or file use. All reported `gpt-6.3-astra`. The [worker proof](../data/goals/RankTwoReplay.lean) imports the reduction and supplies the three arrays as arc pairs. Local search alone is sufficient for these small tasks. The experiment demonstrates integration and a difference between two cost criteria. It cannot establish that the workers discovered the reduction or that a model is necessary.

The [five-site target](../data/goals/Shortest.json) has 23 minimum words of length six. Its backward search reaches 172 live states by the first successful level. Its proof has 285 subproblems because remaining budget is part of the proof node. An independent forward search and the demo check the count. The [diamond](../data/goals/Diamond.json) and [unreachable path](../data/goals/NoPath.json) use caller-supplied graphs. [BeyondBound](../data/goals/BeyondBound.json) was unknown at 32. [Recovered](../data/goals/Recovered.json) proves the same statement with a larger search bound of 49.

## Earlier profile and deadline checks

| Artifact | Unit of analysis | Observation |
|---|---|---|
| [Discovery](../data/discovery.json) | $(n,r,a,q)$ through seven states | 99 cases, 31 strict improvements over the cut, maximum gap 6 |
| [Extension](../data/extension.json) | Cumulative through eight states | 156 cases, 58 strict improvements, maximum gap 9 |
| [Study](../data/study.json) | One rule on one target | 3,366 tasks with three procedures. Rotation valid on 210, fitted cut on 3,366, balanced on 3,366 |
| [Word audit](../data/word-audit.json) | Checked submission | 302 checks, 269 optimal. After deduplication, 229 words, 198 optimal, 199 maps, 99 task-specific profiles |
| [Probes](../data/probes.json) | Rank, ambient size and a budget where the answer set changes, plus zero | Orders 1–12 at $n=r+1,r+3$. All 95,198 tested alternative subsets failed to distinguish the rows |
| [Deadlines](../data/pilot.json) | Function on the natural numbers | 24 valid rows, 20 distinct functions, 3 shared |
| [First catalogue](../data/cover.json) | Full answer list for $(7,5,15)$ | Initial 3 of 4, missing $(1,2)$ |
| [Second catalogue](../data/large.json) | Full answer list for $(17,12,60)$ | Initial 13 of 15, missing $(1,3)$ and $(2,3)$ |

The search comparison finds 17,803 reachable vertices through size seven. Size eight alone adds 57,851. The graph is exhausted before the critic compares the stored words with the other procedure. Neither the Python search nor a finite agreement count supplies the unbounded proof.

## Model calls

The [deadline task](../data/prompt.txt) used three separate same-model Codex proposer tasks without parent context. It asked for no tools and retained all first arrays. Each source proposed eight different functions. The same three regular schedules appeared across sources with multiplicities 3, 2 and 2. A source label alone cannot establish independence.

The single-target [live prompt](../data/live-prompt.txt) gave the optimum length and desired profile. During setup, two calls through the earlier local CLI configuration failed before returning mathematical proposals because the selected model was unavailable. The compatible desktop CLI then produced a six-letter word on its first completed response. The [record](../data/live.json) contains the assessed word and the deterministic proposals. No comparison among CLI versions or inference about model quality is intended.

The parallel trials used Codex CLI 0.179.0-alpha.5.1. All six processes reported the model label `gpt-6.3-astra`. This is the CLI-reported label for these runs. No temperature, seed or fixed model ID was supplied by the script. Prompts requested no tools. The working directories were fresh, with read-only sandbox settings and schema-constrained replies. The archive keeps arrays and categorical status data, excluding terminal transcripts, authentication state and unrelated files.

| Trial | Valid / submitted | Words | Maps | Profiles shared by at least two sources | Union / possible | Deterministic additions |
|---|---:|---:|---:|---:|---:|---:|
| [Seven states](../data/swarm.json) | 15 / 15 | 15 | 14 | 4 | 4 / 4 | 0 |
| [Seventeen states](../data/stress.json) | 15 / 15 | 15 | 11 | 5 | 9 / 15 | 6 |

The [small prompt](../data/swarm-prompt.txt) and [large prompt](../data/stress-prompt.txt) contain neither code lists nor target counts. The first-response arrays are in [swarm.replies.json](../data/swarm.replies.json) and [stress.replies.json](../data/stress.replies.json). At seven states, sources A, B and C covered 4, 4 and 3 profiles respectively. At seventeen states each covered 5. Agent-only counts exclude all repairs. The six remaining pairs were $(1,3),(2,3),(2,4),(1,5),(2,5),(1,7)$. The complete catalogues and all 30 accepted agent words have generated Lean checks. Counts by source, distinct words, distinct maps and overlap for these two trials are computed by Python. The deadline census has its own separate formal proof.

Each trial uses three times the slot budget of an individual proposer. A deterministic generator can solve every instance here. These examples test orchestration, semantic counting and verification. They cannot establish a causal advantage for swarms, general performance in other domains or the originality of a model response.

## Release checks

The [reproduction script](../tools/reproduce.py) binds archived numbers to the literal word lists and rebuilds the proof receipts from data. Deliberate negative tests cover malformed arrays, duplicate labels, omitted submissions, changed indices, inconsistent equality keys, incomplete probe catalogues and unapproved axiom reports. Archive checks were strengthened after review revealed that Python equality alone could equate booleans with integers and that duplicated records could hide ID collisions. The saved results passed the stricter checks. See [the unit tests](../tests) and [combined report](../data/reproduction.json).

The paper’s appendix traces the first word from source B in the seven-state trial. Its zero-based declaration is `submission5`. The formal proof states its validity and compares its length with every other valid representative. The $m=60$ catalogue required increasing the Lean thread stack for kernel reduction. The flag is part of the full replay command. No extra axiom or native shortcut was introduced.
