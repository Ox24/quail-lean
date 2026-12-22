# Reproduce QUAIL

The reference run used Python 3.12.14 on Windows and the standard Lean 4.19.0 release. Run the commands from the repository root. The coordinator and tests require no additional Python packages. Optional plot generation uses [paper/requirements.txt](../paper/requirements.txt).

The name QUAIL stands for Quantifying Unique Answers in Lean. Version 1.2.0 retains the 1.1.0 mathematical results, recorded replies and proof sources. The new `python -m quail` entry point and `python -m census` call the same code. The Lean package name and `Census` imports stay unchanged.

## Portable CLI

Download [the portable file](https://github.com/Ox24/quail-lean/releases/download/v1.2.0/quail.pyz) or build it with `python tools/bundle.py`. From the directory containing the file, try `python quail.pyz prove --example RankTwo`. The default build creates byte-identical `dist/quail.pyz` and `dist/witness-census.pyz` files. The archive extracts project sources into a temporary directory on each invocation. Python and the pinned Lean toolchain are separate dependencies. See [the goal guide](GOALS.md) for user-defined propositions and graph input.

## Offline checks

```sh
python -m unittest discover -s tests -v
python tools/reproduce.py
```

The second command recomputes the fixed-map, tournament and continuation checks, the goal examples, both original search grids, policy trials, probes, deadline study, single-target examples, deterministic catalogues and parallel trial results. It substitutes the saved reply on the hosted path. It compares all generated proof files and the library source digests with the archive. It makes no hosted calls.

For kernel verification, install Lean through [the official setup instructions](https://lean-lang.org/install/). With the pinned release already installed locally the checks can run offline. An Elan installation can select it with `elan toolchain install leanprover/lean4:v4.19.0`.

```sh
lean --version
lake build
lake env lean examples/VerifyQuail.lean
lake env lean lean/Audit.lean
python tools/reproduce.py --lean lean
```

The last command rebuilds the Lean modules in dependency order in a fresh temporary directory. It compares the axiom reports for the library and all 27 regenerated sets of declarations. This takes several minutes. Large literal arrays may require several GB of memory. For a direct toolchain install, replace the final `lean` with the absolute path to the executable. The combined report is written to `runs/reproduction.json`. The [release report](../data/reproduction.json) includes the reference compiler string. Platform differences in the compiler banner are expected.

To check one of the larger examples separately after `lake build`, use a larger thread stack as in the full replay.

```sh
lake env lean -s131072 -j2 data/stress.lean
```

The full command checks 95 library declarations and 361 generated declarations in 27 batches. Repeated examples are intentional, so adding the column of checks gives no measure of solution diversity.

| Batch | Declarations | Interpretation |
|---|---:|---|
| [worked](../data/worked.lean) | 2 | Two words for a single target |
| [live](../data/live.lean) | 3 | One live and two deterministic valid proposals |
| [cover](../data/cover.lean) | 1 | Complete deterministic catalogue, 7 states |
| [large](../data/large.lean) | 1 | Complete deterministic catalogue, 17 states |
| [swarm](../data/swarm.lean) | 16 | 15 agent words and the resulting complete catalogue |
| [stress](../data/stress.lean) | 16 | 15 agent words and the catalogue with six repairs |
| [word-audit](../data/word-audit.lean) | 302 | Primary search, balanced and cut words, plus the worked and live examples |
| [Goal receipts](../data/goals) | 20 | One declaration per proof or refutation in 20 batches. The one unresolved run has a report only. |

Earlier JSON records retain their original library inventories. The library grew from 31 inspected declarations for the first examples to 36 with catalogue verification and 45 with the probe results. Use the combined release report to check all batches against the final source tree.

## Extended checks

```sh
python -m census prove --example RankTwo --out runs/local.json
python -m census prove --file examples/goals/RankTwo.lean --replay data/routing.replies.json --out runs/workers.json
python -m census prove --example CountRoutes --timeout 360 --out runs/count.json
python -m census prove --example Horizon --out runs/horizon.json
python -m census graph 4 1 1 4 4 --circle --lean lean --out runs/five.json
python tools/check_goals.py --lean lean
python tools/check_continuations.py
python tools/check_tournaments.py
python tools/check_maps.py
```

The first two runs supply different certificates to the same conditional theorem. The third counts raw schedules and distinct effects. The fourth proves the exact test horizon. The fifth checks the 23 shortest words of the displayed five-site target. The remaining scripts regenerate the archived experiments in `runs/`. Exact graph search and Lean reduction can take much longer than checking the short universal proof.

## Earlier commands

```sh
python -m census discover --limit 7
python -m census discover --limit 8
python -m census study
python -m census pilot
python -m census solve 7 5 1 2 --lean lean
python -m census cover 17 12 60 --lean lean
python -m census.swarm --lean lean
python -m census.swarm --task 17 12 60 --replay data/stress.replies.json --lean lean
python tools/check_probes.py
python tools/verify_evidence.py --lean lean
```

`discover` traverses the reachable graph through at most eight states. `solve` takes $n,r,a,q$. `cover` takes $n,r,m$. Omit `--lean lean` for a Python replay only. `--jobs 1` serializes the local workers. `--out path.json` selects a new output file. Use a fresh path outside `data/` for additional experiments. The examples default to `runs/`.

The general counting interface accepts JSON triples of strings. The first field labels a source. The second identifies a proved equality block. The third identifies an observation cell. Identical equality keys must imply genuine equality and unequal observations must imply genuine inequality. Use a different block per row if no equalities have been proved.

```sh
python -m census count examples/partial.json
python -m examples.chains
```

The first command returns `[[2,2],[3,1],[3,3],[4,2]]` as the set of feasible (distinct, shared) counts. The second starts two custom workers and checks candidate monotone idempotents of a three-point chain. To extend the coordinator see [the parent](../examples/chains.py) and [the worker](../examples/worker.py). A new worker module is trusted executable code. Restrict its inputs to your intended domain and keep proof templates under verifier control. For an example of a capacity bound on partially observed answers see `prefixes` in [evidence.py](../census/evidence.py).

## Optional hosted runs

All published model outputs can be replayed offline. The following commands deliberately invoke the locally authenticated Codex CLI, can consume account usage, and may give different answers.

```sh
python -m census solve 4 2 1 1 --codex --lean lean
python -m census.swarm --codex-agents 3 --task 7 5 15 --out runs/new-small.json --lean lean
python -m census.swarm --codex-agents 3 --task 17 12 60 --out runs/new-large.json --lean lean
```

The first command supplies a target profile and minimum length, with at most one retry. The parallel runner sends the problem parameters and the task definition without target codes. It uses a fresh read-only working directory per CLI process, requests JSON arrays, and saves first responses in a sibling `.replies.json` before proof checking. It does not publish terminal transcripts or local account information. `CENSUS_CODEX_MODEL` can select a locally supported model. The adapter was exercised with Codex CLI 0.179.0-alpha.5.1 and requires the flags used in [codex.py](../census/codex.py).

For a new tournament trial, issue `python -m census prove --example RankTwo --codex --jobs 3 --out runs/new-routes.json`. The three roles correspond to the three finite graphs of the reduction. Inspect `evidence` in the report to distinguish a worker answer from any substitution by local search.

## Manuscript and explorer

The figures and bibliography source are included. Run the following in `paper/` with pdfLaTeX, IEEEtran, newtx and BibTeX installed.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
bibtex main
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

Optional regeneration from the repository root uses

```sh
python -m pip install -r paper/requirements.txt
python tools/figures.py
python tools/explorer.py
```

The explorer generator uses only the standard library. The [standalone file](../explorer.html) needs no server. The first tab allows replay or manual moves on all 300 rank-two targets on five sites and tests suffix equivalence. The second tab lets readers edit the target on a cycle of size three or four. In the third tab, changing the slider varies the word budget for rank 12 on 17 states. The model trial shown inside is always the observed trial at length 60. The figures use original vector drawings and measured data. Font and PDF metadata can vary between installations.
