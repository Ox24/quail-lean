# Fixed maps and a goal-driven interface

Design record, 22 December 2026. This is a local design record before the new fixed-map searches and proof trials. It is not an external preregistration.

## Questions

1. Wójcik (2024), Section 1, P2, asks for the least nonempty word inducing a specified transformation. Unlike P4 and P5 the original length problem allows missing symbols. Does a minimum exist simultaneously for each letter count? How does requiring every letter change it?
2. Can a command given only a Lean statement return a checked witness or proof? How should it report an unproved claim or a counterexample?
3. Can the same proof loop work outside cycle transformations?

## Predictions to challenge

For a nonconstant realizable map, pick the first input in each cyclic fibre and assign each fibre the least jointly ordered lift of the outputs reaching all its inputs. I expect the sum of those displacements to be the shortest length. I also expect the resulting letter counts to be a simultaneous componentwise minimum. If the least word misses a symbol, requiring a missing symbol should force a whole extra turn by every representative. Requiring all symbols would then cost exactly `n r` additional steps. Constants require a separate check. An individual shortest clockwise distance may undercount the work when several fibres share the same cyclic order constraint.

## Checks

- Compare plain and full lengths with breadth-first search on (map, used-letter set) for all sizes from two through seven, and extend one size if tractable. Keep every failure, including failures of the independent-distance prediction. Check support counts separately from lengths.
- Independently check the per-letter minima on the finite graph, allowing zero cost on every other letter. Test the sharp premium across all reachable nonconstant maps. A finite search cannot prove the general theorem.
- Make the Lean acceptance criterion quantify over competing words. Test constant, nonconstant and full targets, and at least one invalid proposal. Distinguish theorems proved in general from finite certificate runs.
- Test the same interface on elementary mathematical statements outside the transformation library. Include negative or unresolved goals. A search timeout is not a refutation. Check transitive axioms before accepting any result and retain the generated source.
- For a model trial if available, retain the first proposals and record deterministic repairs separately. No significance or model ranking will be inferred. Specific prompts, input files, limits and scoring will be fixed before running those trials.
