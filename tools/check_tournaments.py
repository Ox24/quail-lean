"""Independent finite checks of the rank-two reduction and cost bound."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from census.routing import PUZZLES, trial
from census.runtime import write
from census.tournament import circle_word


def connected(n, arcs):
    for u in range(n):
        seen = {u}
        while True:
            new = {b for a, b in arcs if a in seen} - seen
            if not new:
                break
            seen.update(new)
        if len(seen) != n:
            return False
    return True


def distances(n, arcs):
    """Breadth first in the unquotiented transformation graph."""
    initial = bytes(range(n))
    letters = [(bytes([i]), bytes([j])) for i, j in arcs]
    seen, layer, rank_two = {initial}, [initial], {}
    d = 0
    while layer:
        d += 1
        new = []
        for image in layer:
            for i, j in letters:
                next_image = image.replace(i, j)
                if next_image not in seen:
                    seen.add(next_image)
                    new.append(next_image)
                    if len(set(next_image)) == 2:
                        rank_two[next_image] = d
        layer = new
    expected = n * (n - 1) // 2 * (2**n - 2)
    if len(rank_two) != expected:
        raise AssertionError((n, len(rank_two), expected))
    return rank_two


def all_strong(n):
    edges = list(combinations(range(n), 2))
    maxima = Counter()
    for mask in range(1 << len(edges)):
        tournament = [p if mask >> k & 1 else p[::-1] for k, p in enumerate(edges)]
        if connected(n, tournament):
            maxima[str(max(distances(n, tournament).values()))] += 1
    return {"n": n, "labelled": 1 << len(edges), "strong": sum(maxima.values()),
            "maxima": dict(maxima)}


def targets(n):
    for a, b in combinations(range(n), 2):
        for bits in range(1, (1 << n) - 1):
            yield bytes(b if bits >> i & 1 else a for i in range(n))


def verify(n, table, row):
    # Independent forward application, including on inputs initially merged away.
    final = bytes(range(n))
    for x, y in row["word"]:
        if not (1 <= (y - x) % n <= (n - 1) // 2):
            raise AssertionError("Illegal tournament arc")
        final = final.replace(bytes([x]), bytes([y]))
    if (table != final or row["length"] != len(row["word"]) or
            row["length"] != n - len(row["seeds"]) + len(row["suffix"]) or
            row["length"] > n + 1):
        raise AssertionError((table, row))


def circle(n, plans):
    exact, counts = None, {}
    if n <= 7:
        arcs = [(x, (x + d) % n) for x in range(n) for d in range(1, n // 2 + 1)]
        exact = distances(n, arcs)
        counts = dict(Counter(map(str, exact.values())))
        if max(exact.values()) != (6 if n == 3 else n + 1):
            raise AssertionError("Unexpected rank-two maximum")
    cases, lengths, gaps = Counter(), Counter(), Counter()
    replayed = 0
    if n >= 5:
        for table in targets(n):
            row = circle_word(table)
            verify(n, table, row)
            cases[row["case"]] += 1
            lengths[str(row["length"])] += 1
            if exact is not None:
                gap = row["length"] - exact[table]
                if gap < 0:
                    raise AssertionError((row, exact[table]))
                gaps[str(gap)] += 1
            if row["case"] != "direct":
                verify(n, table, circle_word(table, plans))
                replayed += 1
    return {"n": n, "distances": counts, "constructed": sum(cases.values()),
            "cases": dict(cases), "lengths": dict(lengths), "gaps": dict(gaps),
            "expanded_worker_plans": replayed}


def census(puzzle):
    """Exact raw word counts by multiplicity propagation, retaining idle moves."""
    k = len(puzzle.targets)
    layer = Counter({tuple(range(k)): 1})
    by_length, actions, masks, direct = {}, set(), set(), 0
    for d in range(k + 2):
        count = 0
        for state, mult in layer.items():
            hit = tuple(i for i, v in enumerate(state) if v == puzzle.targets[i])
            if hit[:2] == (0, 1) and d <= 1 + len(hit):
                count += mult
                actions.add(state)
                masks.add(hit)
                if d <= 3:
                    direct += mult
        if count:
            by_length[str(d)] = count
        if d == k + 1:
            break
        new = Counter()
        for state, mult in layer.items():
            for src, dst in puzzle.arcs:
                new[tuple(dst if x == src else x for x in state)] += mult
        layer = new
        if sum(layer.values()) != len(puzzle.arcs) ** (d + 1):
            raise AssertionError("Lost multiplicity")
    return {"words": sum(by_length.values()), "by_length": by_length,
            "actions": len(actions), "credit_sets": len(masks), "fixed_budget": direct}


def study():
    replies = json.loads((ROOT / "data/routing.replies.json").read_text(encoding="utf-8"))
    rows = trial(replies)
    plans = {p.name: rows[p.name][rows[p.name]["selected"]]["word"] for p in PUZZLES}
    return {"tournaments": [all_strong(n) for n in (3, 4, 5)],
            "circulants": [circle(n, plans) for n in (3, 5, 7, 9, 11, 13)],
            "census": {p.name: census(p) for p in PUZZLES}}


if __name__ == "__main__":
    data = study()
    write(ROOT / "runs/tournaments.json", data)
    print(json.dumps(data, indent=1))
