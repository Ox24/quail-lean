"""Test the backward quotient against direct unprojected search and DFA minimization."""
from collections import Counter, defaultdict
from itertools import permutations, product
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from census.directed import search
from census.runtime import write


def forward(n, edges):
    """Apply arcs in ordinary word order, retaining the entire transformation."""
    init = bytes(range(n))
    dist, ways, frontier = {init: 0}, Counter({init: 1}), [init]
    pairs = [(bytes([i]), bytes([j])) for i, j in edges]
    while frontier:
        new = []
        for s in frontier:
            for i, j in pairs:
                t = s.replace(i, j)
                if t not in dist:
                    dist[t] = dist[s]+1
                    new.append(t)
                if dist[t] == dist[s]+1:
                    ways[t] += ways[s]
        frontier = new
    return dist, ways


def reverse_graph(maps, edges):
    """Each vertex is a full transformation. Arcs are prepended."""
    index = {x: i for i, x in enumerate(maps)}
    adjacency = [[index[x[:i] + x[j:j+1] + x[i+1:]] for i, j in edges] for x in maps]
    return index, adjacency


def partition(keys):
    ids = {}
    return [ids.setdefault(k, len(ids)) for k in keys]


def minimize(index, adj, f):
    """Moore refinement, starting with equality to f on the empty prefix."""
    colors = [int(x == f) for x in index]
    depth = 0
    while True:
        new = partition((colors[i], *(colors[j] for j in row)) for i, row in enumerate(adj))
        if max(colors) == max(new):
            return partition(new), depth
        depth += 1
        colors = new


def projected(index, labels):
    return partition(bytes(v if v in labels else 255 for v in x)
                     if labels.issubset(x) else None for x in index)


def states(n, names, family):
    r = len(names)
    if family == "cycle":
        if r == 1:
            return n * (n-1) + 2 - int(n == 2)
        gaps = sum((x+1) % n not in names for x in names)
        return 1 + n*comb(n+gaps-1, r+gaps-1) - (n-1)*int(r+gaps == n)
    if r == n-1:
        from math import factorial
        return 2 + factorial(r)*comb(n, 2)
    return 1 + sum((-1)**j*comb(r, j)*(r+1-j)**n for j in range(r+1))


def check_one(edges, f, dist, ways):
    row = search(edges, f)
    if ((f not in dist and row["status"] != "unreachable") or
            (f in dist and (dist[f], ways[f]) != (row.get("length"), row.get("count")))):
        raise ArithmeticError((edges, f, row, dist.get(f), ways[f]))
    return row


def verify(n, edges, family):
    dist, ways = forward(n, edges)
    index, adj = reverse_graph(dist, edges)
    groups = defaultdict(list)
    for f in dist:
        if len(set(f)) < n:
            groups[frozenset(f)].append(f)
    comparisons, largest = 0, 0
    if n <= 5:
        for t in product(range(n), repeat=n):
            row = check_one(edges, bytes(t), dist, ways)
            comparisons += 1
            largest = max(largest, row.get("count", 0))
    metrics = defaultdict(list)
    for labels, targets in groups.items():
        f = max(targets, key=dist.get)
        ids, horizon = minimize(index, adj, f)
        expected = states(n, labels, family)
        if ids != projected(index, labels) or max(ids)+1 != expected:
            raise ArithmeticError((family, n, f, max(ids)+1, expected))
        metrics[len(labels)].append((dist[f], horizon, expected))
    ranks = {}
    for r, rows in metrics.items():
        longest, horizon, sizes = zip(*rows, strict=True)
        if max(longest) != max(horizon):
            raise ArithmeticError("Wrong horizon")
        if family == "cycle":
            prediction = n-1 if r == 1 else r*(2*n-r-1)
            if max(longest) != prediction:
                raise ArithmeticError((family, n, r, max(longest), prediction))
        ranks[str(r)] = {"images": len(rows), "horizon": max(horizon),
                         "classes": sorted(set(sizes))}
    return {"family": family, "n": n, "maps_including_identity": len(dist),
            "compared": comparisons, "max_multiplicity": largest, "ranks": ranks}


def small():
    pairs = list(permutations(range(3), 2))
    examined = 0
    witness = None
    for flags in product((False, True), repeat=len(pairs)):
        edges = [e for e, ok in zip(pairs, flags, strict=True) if ok]
        dist, ways = forward(3, edges)
        index, adj = reverse_graph(dist, edges)
        for t in product(range(3), repeat=3):
            f = bytes(t)
            check_one(edges, f, dist, ways)
            examined += 1
            if len(set(f)) == 2 and f in dist and not witness:
                ids, _ = minimize(index, adj, f)
                marks = projected(index, frozenset(f))
                if max(ids) < max(marks):
                    witness = {"edges": edges, "table": t, "minimal": max(ids)+1,
                               "projected": max(marks)+1}
    if not witness:
        raise ArithmeticError("No strict example")
    return {"three_site_graphs": 2**len(pairs), "comparisons": examined, "strict": witness}


def study():
    rows = [verify(n, [(i, (i+1) % n) for i in range(n)], "cycle") for n in range(2, 7)]
    for n in (3, 5):
        rows.append(verify(n, [(i, (i+j) % n) for i in range(n)
                               for j in range(1, n//2+1)], "circle"))
    for n in (4, 5):
        arcs = [(i, j) if j == i+1 else (j, i)
                for j in range(1, n) for i in range(j)]
        rows.append(verify(n, arcs, "path-like"))
    result = small()
    result["families"] = rows
    result["total"] = result["comparisons"] + sum(x["compared"] for x in rows)
    return result


if __name__ == "__main__":
    result = study()
    write(ROOT / "runs/continuations.json", result)
    print(result["total"], "forward and backward distance/count comparisons")
    print("Strict example", result["strict"])
