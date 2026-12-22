# From a goal to a checked result with QUAIL

[Download the portable command](https://github.com/Ox24/quail-lean/releases/download/v1.2.0/quail.pyz) or clone the [repository](https://github.com/Ox24/quail-lean). Examples use `python -m quail` from the repository root. The same commands still work with `python -m census`. Replace those three words with `python quail.pyz` when using the portable file. Python 3.12 and the standard library suffice for the searches. Use the pinned [Lean 4.19.0](https://lean-lang.org/install/) for proofs. The portable file includes this project's Lean sources and examples. It does not install Lean or call a model on its own.

## A graph you can change

A move `i:j` sends **all** tokens at site `i` to site `j`. Read arcs from left to right. The first integer in the target is where token 0 must finish. The remaining entries give the other destinations in order. With four sites, choose two paths from 0 to 2.

```sh
python -m quail graph 2 2 2 2 --arcs 0:1 1:2 0:3 3:2 --out runs/diamond.json
python -m quail graph 2 2 2 2 --arcs 0:1 1:2 0:3 3:2 --lean lean --out runs/checked.json
```

This graph has six shortest words. Each uses three arcs. One is `3:2 0:1 1:2`. Removing `0:3` leaves three shortest words. Removing both arcs out of 0 makes the target unreachable. The graph mode allows the empty word for an identity target. The specialized cycle command `map` follows P2 and requires a **nonempty** word.

The same task is a [Lean file](../examples/goals/Diamond.lean). Save a copy as `MyGoal.lean` and edit its arcs or outputs.

```lean
import Census
open Census

def Target : Prop :=
  ∃ w k, Directed.Optimum
    [(0,1),(1,2),(0,3),(3,2)]
    [2,2,2,2] w k
```

```sh
python -m quail prove --file MyGoal.lean --out runs/mine.json
```

The binder `w` asks for a shortest word and `k` for the number of distinct shortest words. The [Lean predicate](../lean/Census/Directed.lean) quantifies over all words and specifies an exhaustive duplicate-free list. The checker need not materialize that list. See the [generated proof](../data/goals/Diamond.lean). For a [negative example](../examples/goals/NoPath.lean), run `python -m quail prove --example NoPath`.

## One theorem, three workers

```sh
python -m quail prove --example RankTwo --out runs/local.json
python -m quail prove --example RankTwo --replay data/routing.replies.json --out runs/recorded.json
python -m quail prove --example Horizon --out runs/horizon.json
python -m quail prove --example CountRoutes --timeout 360 --out runs/alternatives.json
```

1. [RankTwo](../examples/goals/RankTwo.lean) gives the full quantifiers. The adapter dispatches the [three obligations](../research/tournament-plan.md), validates the replies, and inserts witnesses into `Tournament.of_routes`. The generated module imports `Census.TourCases`. It cannot cite the finished theorem in `Census.RankTwo`.
2. The second command reads the [three original worker replies](../data/routing.replies.json). Use that path from a clone or download the JSON separately. Invalid replies remain visible. A local search may fill an unsolved row. The `selected` field in each row tells you which schedule was used.
3. [Horizon](../examples/goals/Horizon.lean) uses the rank-two proof to determine when two suffixes have the same possible prefixes. The sharp uniform distinguishing length for the odd circulant from five sites is `n+1`.
4. [CountRoutes](../examples/goals/CountRoutes.lean) counts every legal certificate for the three exact finite graphs. It also checks the two distinct resulting maps on each graph. This proof can take longer than the main theorem.

To request fresh proposals, use `python -m quail prove --example RankTwo --codex --jobs 3 --out runs/new.json`. This explicitly invokes a locally authenticated Codex CLI, sends three mathematical requests and can consume account usage. The workers receive graph data and the credit rule. Each has one response. They are asked to use no tools. The reduction and proof templates stay with the coordinator. A different set of replies is expected on a new run.

## More examples

| Objective | Command after `python -m quail` |
|---|---|
| Number of minimum words on the pentagon | `graph 4 1 1 4 4 --circle --lean lean` |
| A route within the theorem's bound | `prove '∃ w, Tournament.Routes [4,1,1,4,4] w'` |
| Exact cost of one specified full cycle map | `prove '∃ w, MapCost.Best [1,1,2,3] true w'` |
| Require a particular count of every letter | `map 1 1 2 3 --counts 4 3 3 3` |
| Minimum for a profile | `prove '∃ w, Optimal 4 2 1 1 w'` |
| Check a proposed common threshold | `prove 'UniversalLength 17 12 203'` |
| A universal divisibility claim | `prove '∀ n : Nat, n * (n + 1) * (n + 2) % 6 = 0'` |
| A bounded search with a larger witness | `prove '∃ x : Nat, x*x = 2401' --bound 49` |

The exact `graph` command minimizes for **one** target. The tournament construction can be shorter to compute, but it only promises a word within the uniform bound. The `map` command calculates an answer with Python. Use `prove` for a formal receipt. The optional `--codex` paths are available for the theorem reductions, elementary arithmetic and individual profiles. Graph and fixed-map certificates are local.

## What input is accepted?

The [parser](../census/goals.py) accepts one statement, supplied inline or after `def Target : Prop :=`, optionally preceded by `import Std`, `import Census` and `open Census`. It recognizes the domain forms above, the [bundled examples](../examples/goals) and a [fragment of natural-number arithmetic](../census/arith.py). It does not execute the submitted file.

- Bind up to six distinct ASCII names over `Nat` at the front of a proposition. Use `∀` or `∃`, arithmetic `+ - * / % ^`, comparisons `= ≠ ≤ ≥ < >`, logical connectives `¬ ∧ ∨ → ↔` and parentheses. Exponents are literals up to 12. Subtraction is truncated at zero. The CLI also accepts `forall`, `exists`, `<=`, `>=`, `!=`, `->` and `<->`.
- The input limit is 2,048 characters for a statement and 8 KiB for a file. Arbitrary imports, tactics, user definitions, executable code and unsupported propositions are rejected. Adding a domain requires a parser, a witness search and a trusted proof interface.
- `--budget` limits enumerated tuples or visited graph states, default 50,000. `--bound` defaults to 32. `--timeout` limits each Lean process to 120 seconds by default. Change it up to 600 seconds. `--jobs` sets concurrency from one to eight.
- Graph search accepts up to 63 sites. The Lean graph generator accepts up to 12 sites, 24 distinct arcs, 80 moves, 2,000 proof nodes or 96 live states for a closed-set exclusion proof. The state space may grow exponentially. These are implementation limits. A finite rank-two theorem proof applies to arbitrarily large orders in its stated range.

## Read and recheck the result

Choose a separate `--out name.json` for each experiment. Existing output paths can be reused. A checked run writes the sibling `name.lean`, the selected method, trial outcomes, source hashes and axiom dependencies. From a clone, `lake build` followed by `lake env lean -s131072 -j2 runs/mine.lean` rechecks that file.

| Status | Meaning |
|---|---|
| `proved` | Lean accepted the requested proposition. |
| `refuted` | Lean accepted its negation. |
| `unknown` | No conclusion was checked. The CLI exits with status 3. No new proof is written, and any earlier sibling file is left untouched. |

An invalid input or missing toolchain is a command error. A Python-only graph report records `found`, `unreachable` or `unknown` under `evidence.status`. A graph search can finish even when a certificate exceeds a resource limit. Use the top-level proof status and the named proof file to identify a checked claim.

[Reproduction guide](REPRODUCE.md) · [Formal statements](THEOREMS.md) · [Observed trials](EXPERIMENTS.md) · [Audit of the release](../data/reproduction.json)
