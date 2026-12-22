"""Run from the root with python -m examples.chains. No model or Lean required."""
from census.evidence import support
from census.runtime import Swarm


def example(n=3):
    swarm = Swarm(2, module="examples.worker")
    roles = ("bounds", "ceiling")
    results = swarm.dispatch(*[(name, {"n": n}) for name in roles])
    evidence = []
    for src, batch in zip(roles, results, strict=True):
        for f in batch:
            if len(f) != n or not all(type(y) is int and 0 <= y < n for y in f):
                raise ValueError("Not a map on the chain")
            if sorted(f) != f or any(f[y] != y for y in f):
                raise ValueError("Expected an order-preserving idempotent")
            # The full table fixes the function. Identical observations and
            # identical equality keys therefore force an exact count.
            evidence.append((src, tuple(f), tuple(f)))
    return support(evidence)


if __name__ == "__main__":
    print("Possible (distinct, shared) counts", sorted(example()))
