"""Cross-check the query bound on small ranks and read a certified catalogue."""
import argparse
from itertools import combinations
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from census.cover import certificate
from census.domain import Task, balanced, evaluate, spectrum, verify
from census.lean import read
from census.probes import codes, decode, plan
from census.runtime import write


def measure(n, word, r):
    # Recompute the whole row from the literal word. No divisibility tests here.
    g = evaluate(n, word)
    x = list(range(n))
    out = []
    for _ in range(r):
        x = [g[y] for y in x]
        out.append(sum(j == y for j, y in enumerate(x)))
    return out


def separates(rows, ks):
    seen = set()
    for row in rows:
        obs = tuple(row[i-1] for i in ks)
        if obs in seen:
            return False
        seen.add(obs)
    return True


def check_catalogue(archive, schedule):
    rows = archive["rows"]
    if [(a, q) for a, q, _ in rows] != codes(schedule["target"]["quotas_by_period_from_1"]):
        raise ValueError("Incomplete or duplicate profile list")
    for a, q, word in rows:
        if len(word) != 60:
            raise ValueError("Wrong length for the recorded catalogue")
        verify(Task(17, 12, a, q), word)
    if certificate(17, 12, 60, rows) != read(ROOT / "data/large.lean"):
        raise ValueError("The catalogue is different from the checked literal words")


def study():
    checked, total = [], 0
    for r in range(1, 13):
        for n in (r+1, r+3):
            all_pairs = codes(spectrum(n, r, n*r)["quotas_by_period_from_1"])
            measured = {}
            for a, q in all_pairs:
                word = balanced(Task(n, r, a, q))
                measured[a, q] = (len(word), measure(n, word, r))
            for length in sorted({0, *(v[0] for v in measured.values())}):
                visible = {k: v[1] for k, v in measured.items() if v[0] <= length}
                schedule = plan(n, r, length)
                probes = schedule["probes"]
                if set(visible) != set(codes(schedule["target"]["quotas_by_period_from_1"])):
                    raise ValueError("Wrong set of attainable profiles")
                for pair, row in visible.items():
                    if decode(schedule, [row[k-1] for k in probes]) != pair:
                        raise ValueError("Wrong probe decoding")
                # A separating subset has separating supersets. Testing every
                # size one below the prediction thus rules out every smaller size.
                trials = 0
                if probes:
                    for alt in combinations(range(1, r+1), len(probes)-1):
                        trials += 1
                        if separates(visible.values(), alt):
                            raise ValueError(f"Shorter plan {alt} at {(n, r, length)}")
                total += trials
                checked.append([n, r, length, len(visible), len(probes), trials])
    archive = json.loads((ROOT / "data/large.json").read_text(encoding="utf-8"))
    schedule = plan(17, 12, 60)
    check_catalogue(archive, schedule)
    observed = []
    for a, q, word in archive["rows"]:
        row = measure(17, word, 12)
        response = [row[k-1] for k in schedule["probes"]]
        if decode(schedule, response) != (a, q):
            raise ValueError("Archived answer did not decode")
        observed.append({"code": [a, q], "full": row, "selected": response})
    return {"panel_count": len(checked), "alternatives": total,
            "columns": ["n", "r", "length", "reachable", "queries", "alternatives"],
            "panels": checked, "schedule": schedule, "observed": observed}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, default=ROOT / "runs" / "probes.json")
    args = p.parse_args()
    result = study()
    print(result["panel_count"], "panels,", result["alternatives"], "shorter plans excluded")
    print("Decoded", len(result["observed"]), "archived answers with", result["schedule"]["probes"])
    write(args.out, result)
