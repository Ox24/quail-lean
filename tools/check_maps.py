"""Independent finite graph and one zero-one shortest path search per site."""
from collections import Counter, defaultdict, deque
from itertools import product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from census.maps import obstruction, solve_map
from census.runtime import write


def graph(n):
    states = [(bytes(range(n)), 0)]
    index = {states[0]: 0}
    steps = [0]
    arcs = []
    # Enumerate reachable (transformation, support) pairs without a length cutoff.
    for p, (image, support) in enumerate(states):
        row = []
        for i in range(n):
            new = image.replace(bytes([i]), bytes([(i + 1) % n]))
            key = new, support | (1 << i)
            if key not in index:
                index[key] = len(states)
                states.append(key)
                steps.append(steps[p] + 1)
            row.append(index[key])
        arcs.append(row)
    return states, arcs, steps


def zero_one(arcs, paid):
    costs = [len(arcs)] * len(arcs)
    costs[0] = 0
    queue = deque([0])
    while queue:
        p = queue.popleft()
        for letter, q in enumerate(arcs[p]):
            c = costs[p] + (letter == paid)
            if c < costs[q]:
                costs[q] = c
                if letter == paid:
                    queue.append(q)
                else:
                    queue.appendleft(q)
    return costs


def audit(n):
    states, arcs, length = graph(n)
    costs = [zero_one(arcs, j) for j in range(n)]
    by_map = defaultdict(dict)
    for k, (image, mask) in enumerate(states):
        if k:
            by_map[image][mask] = k
    full = (1 << n) - 1
    premium, strict, constants = 0, 0, 0
    first = None
    saving = Counter()
    for image, reached in by_map.items():
        table = list(image)
        a = solve_map(table)
        b = solve_map(table, full=True)
        for row, keys in [(a, list(reached.values())), (b, [reached[full]])]:
            if (row["length"] != min(length[k] for k in keys) or
                    row["counts"] != [min(c[k] for k in keys) for c in costs]):
                raise AssertionError((image, row))
        support = sum(1 << i for i in set(a["word"]))
        if {support, full} != reached.keys():
            raise AssertionError(("support", image))
        delta = b["length"] - a["length"]
        saving[str(delta)] += 1
        if a["rank"] == 1:
            constants += 1
            if (a["length"], delta) != (n - 1, 1):
                raise AssertionError(("constant", image))
        else:
            if delta != (n * a["rank"] if support != full else 0):
                raise AssertionError(("extra turn", image))
            premium += int(support != full)
            naive = sum((image[i] - i) % n for i in a["starts"])
            if naive < a["length"]:
                strict += 1
                if first is None:
                    first = {"table": table, "independent": naive, "minimum": a["length"]}
    # Check every table, including nonmembers, through order six.
    tested = 0
    if n <= 6:
        for t in product(range(n), repeat=n):
            if (obstruction(t) is None) != (bytes(t) in by_map):
                raise AssertionError(("recognition", t))
            tested += 1
    return {"n": n, "maps": len(by_map), "states": len(states),
            "constants": constants, "extra_turn": premium,
            "independent_underestimate": strict, "first_underestimate": first,
            "premium_histogram": dict(saving), "tables_classified": tested,
            "lengths": 2 * len(by_map), "site_minima": 2 * n * len(by_map)}


def study():
    return [audit(n) for n in range(2, 9)]


if __name__ == "__main__":
    data = study()
    write(ROOT / "runs/maps.json", data)
    print({k: sum(row[k] for row in data) for k in
           ("maps", "constants", "lengths", "site_minima", "extra_turn",
            "independent_underestimate", "tables_classified")})
