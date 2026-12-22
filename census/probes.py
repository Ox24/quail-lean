"""Identify a valid profile using a minimum set of fixed return probes.

One query reveals the count at one chosen k in 1..r. This is a query model,
not a bound on the number of steps to compute powers of a given map.
"""
from itertools import combinations
from math import gcd

from .domain import spectrum


def codes(caps):
    return [(a, q) for q, size in enumerate(caps, 1) for a in range(1, size+1)]


def answers(a, q, probes):
    return tuple(a*q if k % q == 0 else 0 for k in probes)


def separate(pairs, probes):
    return len({answers(a, q, probes) for a, q in pairs}) == len(pairs)


def exhaustive(caps):
    """Small-rank cross-check. Stop at the first successful subset by size."""
    pairs = codes(caps)
    r = len(caps)
    if r > 14:
        raise ValueError("Exhaustive comparison is limited to 14 columns")
    for size in range(r+1):
        for ks in combinations(range(1, r+1), size):
            if separate(pairs, ks):
                return list(ks)
    raise RuntimeError("Two indistinguishable codes")


def select(caps):
    """Probe.plan for r >= 7. A finite search handles the six smaller ranks."""
    r = len(caps)
    if r < 7:
        return exhaustive(caps)
    high = [q for q in range(r//2+1, r+1) if caps[q-1]]
    middle = [q for q in range(r//3+1, r//2+1) if caps[q-1] >= 2]
    required = middle + high
    skip = next(i for i in range(r, r//2, -1) if gcd(i, 30) == 1)
    if skip not in required:
        return required[1:]
    return [k for k in required if k != skip]


def plan(n, r, length):
    target = spectrum(n, r, length)
    caps = target["quotas_by_period_from_1"]
    ks = select(caps)
    return {"target": target, "probes": ks, "queries": len(ks),
            "method": "Probe.minimum_test" if r >= 7 else "exhaustive"}


def decode(schedule, observation):
    """The caller must establish membership in the promised input domain."""
    ks = schedule["probes"]
    if len(ks) != len(observation) or any(type(x) is not int or x < 0 for x in observation):
        raise ValueError("Expected one natural return count per probe")
    pairs = codes(schedule["target"]["quotas_by_period_from_1"])
    hits = [(a, q) for a, q in pairs if answers(a, q, ks) == tuple(observation)]
    if len(hits) != 1:
        raise ValueError("Evidence has no unique admissible profile")
    return hits[0]
