# Witness Census

**Timur Tasci · Independent Researcher**

[Read the paper](paper/main.pdf) · [Explore the example offline](https://github.com/Ox24/witness-census/releases/download/v1.0.0/explorer.html) · [Lean proofs](lean/Census) · [Reproduction guide](research/REPRODUCE.md) · [Research profile](https://ox24.github.io/)

**Certified Solution Counts for Agent Swarms and Sharp Word Lengths on a Directed Cycle**

Research preprint · Version 1.0.0 · 22 December 2026

Three agents each submitted five words. All fifteen were valid. How many different answers did they find, and how many did they miss?

The answer depends on what must agree. In the 17-state trial the fifteen words induced eleven different maps. Those maps represented nine of the fifteen possible sequences of return counts. A theorem identifies the six missing classes. A constructor fills the gaps, and Lean checks the finished catalogue against **every** full word of the specified rank and length.

<img src="paper/figures/swarm.svg" alt="Agent submissions by profile. On seven states all four profiles appeared. On seventeen states the agents covered nine classes and the constructor supplied six more." width="920">

## Try it

Run from the root of a clone with Python 3.12. The default commands use the standard library and local data. No model login is needed.

```sh
python -m census spectrum 17 12 60
python -m census probes 17 12 60 --values 0 6 0 0 6 0 6
python -m census.swarm --task 17 12 60 --replay data/stress.replies.json
```

The first command counts 15 attainable profiles. The second identifies two cycles of length three using seven probes. The third replays the archived agent replies, separates repeated answers and constructs exactly the missing classes.

For a small end-to-end proof, install the pinned Lean 4.19.0 toolchain and run

```sh
lake build
python -m census solve 4 2 1 1 --lean lean
python -m census cover 7 5 15 --lean lean
```

The first check certifies a six-letter optimum. The second checks a complete four-row catalogue. Generated JSON and Lean files appear under `runs/`. A Python-only run is labeled separately. For a full rebuild use `python tools/reproduce.py --lean lean`.

The [offline explorer](explorer.html) is self-contained. Download it and open it locally to vary the length, inspect all 35 profiles, and compare the seven-probe example with the agent submissions. The archived trial is fixed at length 60.

## The mathematics

Let letter $i$ move state $i$ to its successor modulo $n$ and fix every other state. A full word uses every letter. Its rank $r$ is its number of distinct outputs. Its profile counts the fixed points of each positive iterate of the resulting map.

At rank $1 \le r < n$, exactly the pairs $a,q\ge 1$ with $aq\le r$ occur. A pair means $a$ cycles of common length $q$. Write $r=qc+e$ with $0\le e<q$. The **minimum full word length** for this profile is

$$
L_{n,r}(a,q)=a(n-r)+(q-e)c^2+e(c+1)^2.
$$

Every greater length is attainable. The maximum minimum is $nr$. This answers [Wójcik’s P4 and P5](https://link.springer.com/article/10.1007/s00233-024-10482-2) and gives finer costs for each profile. The answers are presented as a preprint. The literature comparison is limited to the work reviewed.

<img src="paper/figures/budget.svg" alt="At rank 12 on 17 states there are 15 affordable profiles at length 60. All 35 first become available at length 204." width="890">

Two additional results govern what the evaluator can certify.

- **Minimum probes.** At ranks at least seven, the paper gives the exact fewest fixed iterate queries in the range from 1 to $r$ that distinguish all admissible profiles at a given budget. At $(17,12,60)$ the list is $5,6,7,8,9,10,12$. The input must already meet the alphabet, rank and length conditions.
- **Partial equality.** With proved equalities and observations that can refute equality, the evaluator returns the feasible pairs of distinct and shared answers. At three distinct answers the shared count can be one or three while two is impossible. Run `python -m census count examples/partial.json`.

See the [formal statement guide](research/THEOREMS.md) and [literature notes](research/SOURCES.md).

## Agent framework

Witness Census runs trusted local workers over JSON. A worker can be a search algorithm, a small rule learner or a model client. The coordinator checks the proposed objects. Lean receives integer data through fixed proof templates. The [adapter example](examples/chains.py) shows how to reuse the workers and equality evaluator on another task.

<img src="paper/figures/architecture.svg" alt="Task parameters and a definition of equality guide proposal processes. Independent checks and Lean proofs support the answer count." width="880">

For a **fresh** model trial, use the following only if you intend to invoke an authenticated Codex CLI. It sends a public mathematical prompt to each process and can consume account usage.

```sh
python -m census.swarm --codex-agents 3 --task 7 5 15 --lean lean
```

Each process gets one response. The run preserves the raw arrays before checking them. The [recorded trial designs and outcomes](research/EXPERIMENTS.md) distinguish the model-only counts from deterministic repairs. Fresh samples can differ.

## What was checked

| Question | Result | Evidence |
|---|---|---|
| Can the initial cut rule always minimize length? | 31 shorter solutions among 99 cases through seven states | [Search](data/discovery.json) · [First counterexample](lean/Census/Receipt.lean) |
| Does the proof predict the omissions? | Exact excess for every admissible pair | [Gap theorem](lean/Census/Gap.lean) |
| Does the fitted rule generalize? | 3,366 valid words, 1,788 optimal | [Training and evaluation](data/study.json) |
| How many probes suffice? | 406 panels and 95,198 smaller plans excluded | [Probe theorem](lean/Census/ProbeWords.lean) · [Data](data/probes.json) |
| Can real model outputs be checked? | 30 valid submissions across two parallel trials | [Small trial](data/swarm.lean) · [Large trial](data/stress.lean) |
| Does the count transfer to another domain? | 24 periodic deadline functions, 20 distinct, 3 shared | [Proof](lean/Census/Deadline.lean) · [Data](data/pilot.json) |

The [full replay report](data/reproduction.json) records the source digests and transitive axiom dependencies. The paper explains which statements are formalized and which are mathematical or empirical arguments outside Lean.

## Relationship to earlier work

[Quantifier-Scoped Neural Agents for P versus NP](https://doi.org/10.5281/zenodo.22723333) proposed a way to control dependencies between agent-generated proof obligations. This study asks what it takes to certify an entire set of answers and quantify what is still missing. Its application is finite transformation semigroups. It makes no claim about the resolution of P versus NP.

The mathematical development, implementation, proofs and manuscript were AI-assisted. The limited trials support the reported demonstrations only. This is a research preprint without external peer review.

[LaTeX source](paper/main.tex) · [BibTeX](paper/citation.bib) · [Release](https://github.com/Ox24/witness-census/releases/tag/v1.0.0) · [Google Scholar](https://scholar.google.com/citations?user=vGpBxbYAAAAJ&hl=en)

Copyright © 2026 Timur Tasci · [Contact](mailto:0x24df@gmail.com)
