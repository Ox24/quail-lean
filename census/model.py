"""A finite hypothesis class for a reconstruction experiment.

The grammar was designed with knowledge of the proof. Only this small rule
selection problem is learned from data. It does not generate proof terms.
"""
from itertools import product

from .domain import Task, evaluate, expand, signature, tasks


def catalogue(limit):
    rows = []
    for r in range(1, limit + 1):
        dummy = Task(r + 1, r, 1, 1)
        for c in range(r):
            for h in range(1, r + 1):
                if c == 0 and h != r:
                    continue
                image = evaluate(r + 1, expand(dummy, c, h))
                rank, a, q = signature(image)
                if rank != r:
                    raise ValueError("Malformed cut")
                rows.append([r, a, q, c, h])
    return rows


def predict(theta, r, a, q):
    b, s, k, w, d = theta
    c = (r + b) // q
    h = (r - q * c + s) * (c + k) + w * a + d
    return c, h


def fit(rows, limit):
    feasible = set(map(tuple, rows))
    grid = sorted({t.key[1:] for t in tasks(limit + 1)})
    models = list(product((-1, 0), range(-2, 2), range(3), range(3), range(-2, 3)))
    trace = []
    for r, a, q in grid:
        models = [h for h in models if (r, a, q, *predict(h, r, a, q)) in feasible]
        trace.append([r, a, q, len(models)])
    if not models:
        raise ValueError("No consistent hypothesis")
    return {"versions": models, "trace": trace, "initial": 360}
