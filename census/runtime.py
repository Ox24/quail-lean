"""Run trusted local workers with bounded time and deterministic aggregation."""
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

from .domain import Task, balanced, optimum, verify

ROOT = Path(__file__).resolve().parents[1]


def pack(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)


def digest(value):
    return sha256(pack(value).encode()).hexdigest()


def write(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + "\n",
                    encoding="utf-8", newline="\n")


def worker(request, module="census.agents"):
    out = subprocess.run([sys.executable, "-m", module], input=pack(request),
                         text=True, capture_output=True, timeout=180, cwd=ROOT, check=False)
    if out.returncode:
        raise RuntimeError(f'{request["role"]} failed: {out.stderr[-1200:]}')
    return json.loads(out.stdout)


class Swarm:
    """One trusted Python module per pool. Only JSON payloads cross the boundary."""

    def __init__(self, jobs=3, module="census.agents"):
        if not isinstance(module, str) or not all(p.isidentifier() for p in module.split(".")):
            raise ValueError("Expected the dotted name of a trusted worker module")
        self.module = module
        if type(jobs) is not int or not 1 <= jobs <= 16:
            raise ValueError("Use 1..16 workers")
        self.jobs, self.log = jobs, []

    def dispatch(self, *requests):
        batch = [{"role": role, "payload": data} for role, data in requests]
        with ThreadPoolExecutor(max_workers=self.jobs) as pool:
            results = list(pool.map(partial(worker, module=self.module), batch))
        for req, result in zip(batch, results):
            self.log.append({"role": req["role"], "input": digest(req), "output": digest(result)})
        return results


def discover(limit=7, jobs=3):
    if not 2 <= limit <= 8:
        raise ValueError("Use 2..8 states")
    swarm = Swarm(jobs)
    rows, shortest, sizes = [], [], {}
    for n in range(2, limit + 1):
        cuts, bfs = swarm.dispatch(("constructor", {"n": n}), ("breadth", {"n": n}))
        sizes[n] = bfs["states"]
        rows.extend(cuts)
        shortest.extend(bfs["answers"])
    result, = swarm.dispatch(("critic", {"candidates": rows, "shortest": shortest}))
    return {"summary": result, "states": sizes, "events": swarm.log,
            "constructor": rows, "breadth": shortest}


def study(jobs=3):
    swarm = Swarm(jobs)
    rows, = swarm.dispatch(("catalogue", {"limit": 6}))
    models, = swarm.dispatch(("fit", {"rows": rows, "limit": 6}))
    theta = models["versions"][0]
    grid = [[r + d, r, a, q] for r in range(7, 33) for d in (1, 3)
            for a in range(1, r + 1) for q in range(1, r // a + 1)]
    policies = ["rotation", "induced", "balanced"]
    panels = swarm.dispatch(*[("panel", {"policy": k, "grid": grid, "theta": theta})
                               for k in policies])
    results = {}
    for k, panel in zip(policies, panels):
        if [row[:4] for row in panel] != grid:
            raise ValueError("Mismatched task order")
        results[k] = {"total": len(panel), "valid": sum(row[-1] is None for row in panel),
                      "optimal": sum(row[-2] == 0 for row in panel),
                      "max_excess": max(row[-2] or 0 for row in panel)}
    return {"training": rows, "model": models, "summary": results, "events": swarm.log,
            "columns": ["n", "r", "a", "q", "length", "excess", "error"],
            "panels": dict(zip(policies, panels))}


def compare(search):
    """Post-discovery extension. Recheck every stored optimum and a fresh word."""
    matches = 0
    for row in search["breadth"]:
        t = Task(*row["task"])
        word = balanced(t)
        verify(t, word)
        verify(t, row["word"])
        if len(row["word"]) != optimum(t) or len(word) != optimum(t):
            raise ValueError(f"Length disagreement on {t}")
        matches += 1
    return matches
