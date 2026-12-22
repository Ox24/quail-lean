# Experiments and provenance

All experiments below took place on 22 December 2026. This is AI-assisted research. A coordinator and Codex agents contributed to the constructions, formal proofs, implementation, checks and writing. The proof work involved both proposing and criticizing mathematics, including fixing interfaces for the separate trajectory, anchor and routing lemmas. The local software implements the resulting proposal, comparison and verification procedures. It did not discover the entire theory on its own.

## Order of work

1. The first construction answered P4 and P5 with a universal upper bound. The [deadline pilot protocol](protocol.md) governed the independent example. The three arrays were preserved in [source order](../data/proposals.json).
2. The [search plan](search-plan.md) in commit `822163a` asked whether the first cut word minimizes the length of each class. The graph search had no target counts or sharp cost formula. It found a shorter representative on four states. This design record was kept locally and is not an external preregistration.
3. The sharp formula followed the comparison. The proof work separated the charge to distinct trajectories, the window inequality, the construction that routes every interval, and its orbit calculation. The first counterexample now has a proof of global optimality.
4. The small rule learner was a retrospective experiment. Its 360 hypotheses were designed knowing the first construction. Version-space filtering selected a single rule. The rotation and balanced procedures are deterministic controls. There was no training of a neural network.
5. The quota result led to whole-catalogue verification. The fixed-probe question arose during the analysis of partial evidence. The extra eight-state search and the checks of 406 probe panels were supplementary.
6. Two subsequent sets of parallel model calls tested whether the verifier could distinguish validity from coverage. [Trial one](swarm-plan.md) was specified in `1e7d5ae` with the runner committed in `4915702`. [Trial two](stress-plan.md) was designed after observing trial one and committed in `2a24591` before its new calls.

## What was observed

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
