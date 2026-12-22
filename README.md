# Witness Census

**Timur Tasci · Independent Researcher**<br>
Sharp Word Lengths on Cycles and Tournaments with Certified Solution Counts for Agent Swarms<br>
Research preprint · Version 1.1.0 · 22 December 2026

[Paper](paper/main.pdf) · [Interactive experiments](https://ox24.github.io/witness-census/explorer.html) · [Download CLI](https://github.com/Ox24/witness-census/releases/download/v1.1.0/witness-census.pyz) · [Lean goals](research/GOALS.md) · [Reproduce](research/REPRODUCE.md) · [Research profile](https://ox24.github.io/)

## Can five sites force six moves?

Start with one token at each site. A move sends all tokens at one site forward by one or two steps around a pentagon. The target `[4,1,1,4,4]` has **23 shortest words of length six**. No five moves work. [Play the example](https://ox24.github.io/witness-census/explorer.html#routes) or inspect the [Lean proof of the optimum and count](data/goals/Shortest.lean).

<img src="paper/figures/tournament.svg" alt="Five-site tournament with a six-move route for the displayed target. Of the 300 two-valued maps, 50 need six moves." width="920">

The general question is [Conjecture 4.2 of Cameron, Castillo-Ramirez, Gadouleau and Mitchell](https://doi.org/10.1007/s10801-016-0703-9). For every odd $n\ge5$, the circulant tournament minimizes the worst shortest-word length at rank two among strong tournaments. The value is **$n+1$**. [Lean checks this infinite statement](lean/Census/RankTwo.lean). Higher ranks are outside this result. The original Table 2 already records six at order three.

The proof reduces the exceptional configurations at all orders to [three small graphs](research/tournament-plan.md). An ending that already solves $s$ inputs costs only $n-s$ further moves to complete if its successes include a root of each color. Three agents supplied [first replies](data/routing.json). An independent search found another set. Both sets discharge the same three premises of [the reduction theorem](lean/Census/TourCases.lean). The finite tasks have [2,208 combinations of accepted words and eight combinations of induced maps](data/goals/CountRoutes.lean). The workers were given the reduction. They supplied the missing schedules.

## Give the framework a goal

Download [`witness-census.pyz`](https://github.com/Ox24/witness-census/releases/download/v1.1.0/witness-census.pyz) and run it with Python 3.12 and Lean 4.19.0 on your path. Everything below runs locally. The first command needs only Python.

```sh
python witness-census.pyz graph 4 1 1 4 4 --circle
python witness-census.pyz prove --example RankTwo --out runs/rank.json
python witness-census.pyz prove --example Shortest --out runs/count.json
python witness-census.pyz prove --example Horizon --out runs/merge.json
```

From a clone, substitute `python -m census`. Use `--file` for your own supported Lean proposition. The [goal guide](research/GOALS.md) describes the grammar, outputs and limits. Here is a graph with two paths to site 2.

```sh
python -m census graph 2 2 2 2 --arcs 0:1 1:2 0:3 3:2 --lean lean
python -m census prove --file examples/goals/Diamond.lean
python -m census prove '∀ n : Nat, n * (n + 1) * (n + 2) % 6 = 0'
```

The diamond graph has six minimum-length words. Each uses three moves. A checked run writes the Lean source and a JSON trace. The prover can certify a witness or the negation of the submitted statement. An exhausted search is reported as `unknown`. No model login is needed for deterministic search or replay.

## Which endings can be merged?

Two proposed endings are equivalent if exactly the same prefixes complete them. On strong tournaments and directed cycles a marked vector gives the coarsest safe classification for a fixed attainable target. At rank two on the five-site circulant, this reduces 3,006 transformations to 181 classes. The [sharp test length](data/goals/Horizon.lean) over the odd circulants from five sites is $n+1$. The [general graph solver](census/directed.py) also works when this classification keeps some redundant states.

<img src="paper/figures/continuations.svg" alt="A comparison of four endings and the number of new projected states reached at each backward search depth." width="900">

## One prescribed map on a cycle

[Edit a map](https://ox24.github.io/witness-census/explorer.html#maps) or provide a zero-based list of outputs. [Wójcik’s P2](https://doi.org/10.1007/s00233-024-10482-2) asks for the shortest nonempty word realizing that exact transformation. The ordinary minimum allows letters to be absent.

```sh
python -m census map 1 1 2 3
python -m census map 1 1 2 3 --full
python -m census map 1 1 2 3 --counts 4 3 3 3
python -m census prove '∃ w, MapCost.Best [1,1,2,3] true w'
```

The ordinary minimum here is one. Requiring all letters raises it to 13. For every attainable nonconstant map of rank $r$, requiring a missing letter adds a full turn for each representative, or $nr$ moves. Lean checks the [complete set of possible letter counts](lean/Census/MapSpectrum.lean) and [the sharp maximum minimum length](lean/Census/MapMaximum.lean) of $r(2n-r-1)$ over maps of rank $2\le r<n$.

## Count the return profiles

[Explore the 17-site trial](https://ox24.github.io/witness-census/explorer.html#profiles). Three agents each submitted five words. All fifteen were valid and produced eleven maps. Their maps covered nine of fifteen attainable return profiles. Lean checked each word and the catalogue containing the six missing classes supplied by the constructor.

<img src="paper/figures/swarm.svg" alt="Agent submissions by profile. On seven states all four profiles appeared. On seventeen states the agents covered nine classes and the constructor supplied six more." width="920">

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

The [offline explorer](explorer.html) is self-contained. Download it to try all 300 rank-two targets on five sites, edit all 283 cycle tables on three and four sites, or inspect all 35 profiles across 205 budgets. The archived trial is fixed at length 60.

### Profile length formula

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
python -m census prove --example RankTwo --codex --out runs/fresh.json
python -m census.swarm --codex-agents 3 --task 7 5 15 --lean lean
```

Each process gets one response. The run preserves the raw arrays before checking them. The [recorded trial designs and outcomes](research/EXPERIMENTS.md) distinguish the model-only counts from deterministic repairs. Fresh samples can differ.

## What was checked

| Question | Result | Evidence |
|---|---|---|
| Is the universal tournament bound met? | 772,656 targets constructed, including 970 exceptional targets | [Checks](data/tournaments.json) · [Worker proof](data/goals/RankTwoReplay.lean) |
| Does the graph solver match forward search? | 11,673 comparisons of reachability, length and multiplicity | [Data](data/continuations.json) · [Verifier](lean/Census/Directed.lean) |
| Do the fixed-map formulas match finite minima? | 66,867 maps and 1,030,146 letter minima | [Data](data/maps.json) |
| Can the initial cut rule always minimize length? | 31 shorter solutions among 99 cases through seven states | [Search](data/discovery.json) · [First counterexample](lean/Census/Receipt.lean) |
| Does the proof predict the omissions? | Exact excess for every admissible pair | [Gap theorem](lean/Census/Gap.lean) |
| Does the fitted rule generalize? | 3,366 valid words, 1,788 optimal | [Training and evaluation](data/study.json) |
| How many probes suffice? | 406 panels and 95,198 smaller plans excluded | [Probe theorem](lean/Census/ProbeWords.lean) · [Data](data/probes.json) |
| Can real model outputs be checked? | 30 valid submissions across two parallel trials | [Small trial](data/swarm.lean) · [Large trial](data/stress.lean) |
| Does the count transfer to another domain? | 24 periodic deadline functions, 20 distinct, 3 shared | [Proof](lean/Census/Deadline.lean) · [Data](data/pilot.json) |

The [full replay report](data/reproduction.json) contains 95 library checks and 361 generated declaration checks across 27 batches, including repeated examples. It records the source digests and transitive axiom dependencies. The paper explains which statements are formalized and which are mathematical or empirical arguments outside Lean.

## Relationship to earlier work

[Quantifier-Scoped Neural Agents for P versus NP](https://doi.org/10.5281/zenodo.22723333) proposed a way to control dependencies between agent-generated proof obligations. This study asks what it takes to certify an entire set of answers and quantify what is still missing. Its application is finite transformation semigroups. It makes no claim about the resolution of P versus NP.

This research preprint has not undergone external peer review. The trials demonstrate how to check coverage on the reported tasks. They provide no estimate of performance on other problems.

[LaTeX source](paper/main.tex) · [BibTeX](paper/citation.bib) · [Release](https://github.com/Ox24/witness-census/releases/tag/v1.1.0) · [Google Scholar](https://scholar.google.com/citations?user=vGpBxbYAAAAJ&hl=en)

Copyright © 2026 Timur Tasci · [Contact](mailto:0x24df@gmail.com)
