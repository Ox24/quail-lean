# Tournament rank two, design and evaluation record

22 December 2026. A local design record for the goal-driven experiment. This is not an external preregistration.

Cameron, Castillo-Ramirez, Gadouleau and Mitchell, [section 4, Conjecture 4.2](https://doi.org/10.1007/s10801-016-0703-9), propose an extremal formula for strong tournaments. We address only rank two, odd `n = 2m+1` with `m ≥ 2`. Direct exploration of the path-like and circulant tournaments through seven vertices preceded this design. In particular the directed triangle has rank-two maximum six. Treat it separately. The formula being tested for larger odd orders is `n+1`.

## Mathematical reduction

Color each input by its prescribed output. In each color choose a root reachable from the rest of that color along monochromatic paths. A suffix of moves that sends both roots to their correct targets can be extended backwards by one move per uncovered input. Additional inputs already correct under the suffix pay for extra moves. If either root can reach its target in at most one step, a short scheduling argument should suffice. If no such choice is possible, the forward semicircle from each extremal root must lie entirely in the other color. Rotate to roots `0,m`. The first target lies in `m+1..2m` and the second in `0..m−1`.

The remaining goal is to find suffixes on the three abstract graphs below. The first two vertices are roots. Each other successful input yields an extra move of budget. Every arc replaces all occurrences of its source by its target. The graphs deliberately omit arcs whose direction is unnecessary or uncertain. Targets index vertices in zero-based order.

| Case | Vertices in cyclic coordinates | Targets | Available arcs |
| --- | --- | --- | --- |
| return | 0, m, w, a with w and a distinct in the upper half | 3 0 3 3 | 01 12 13 20 30 |
| coincide | 0, m, a=2m, b | 2 3 2 3 | 01 03 31 12 20 23 |
| separate | 0, m, 2m, a, b with a<2m | 3 4 3 3 4 | 01 04 41 12 13 20 24 30 32 |

The mathematical design already suggests a four-move schedule. The experiment asks whether workers supplied only the graph, targets, required roots and budget recover usable plans. They receive no move sequence or preferred extra input. No credit for inventing the mathematical reduction is assigned to these workers.

## Protocol

- Each puzzle is dispatched separately to one read-only Codex CLI worker. Use one attempt per puzzle and retain all parseable outputs including failures. No tools, files or feedback are requested. Use the same prompt template for each. Record the observed model name where available.
- Independently run a local breadth-first worker for each puzzle. Compare a fixed three-move budget against the credit for additional successful inputs. Enumerate in listed arc order, merging states by current map. Check the returned words and the transfer theorem in Lean. Keep model trials and local search results separate. Record any repairs.
- Certify the general upper and lower bounds. Independently enumerate distances of all rank-two targets for the circulants of orders three, five and seven. No finite sweep alone implies the formula. Where feasible, compare against all strong tournaments through order five.
- Do not infer publication priority from a citation search, the success of formal verification or the date of the original question.
