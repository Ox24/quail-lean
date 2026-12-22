"""Generate a self-contained offline explorer for the 17-state case."""
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from census.domain import Task, balanced, canonical, expand, optimum, spectrum, tasks, verify
from census.probes import decode, plan
from census.runtime import pack


def model():
    archive = json.loads((ROOT / "data/stress.json").read_text(encoding="utf-8"))
    rows = {}
    for (a, q, word), src in zip(archive["catalogue"], archive["final_sources"], strict=True):
        verify(Task(17, 12, a, q), word)
        if len(word) != 60 or (a, q) in rows:
            raise ValueError("Invalid trial catalogue")
        rows[a, q] = (src, word)
    results = []
    for task in tasks(17):
        if task.r != 12:
            continue
        w = balanced(task)
        image = verify(task, w)
        if len(w) != optimum(task):
            raise ValueError("Wrong length")
        src, trial = rows.get((task.a, task.q), (None, None))
        results.append({"a": task.a, "q": task.q, "minimum": len(w), "word": w,
                        "image": image, "cut": len(expand(task, *canonical(task))),
                        "source": src, "trial": trial})
    queries = []
    for m in range(205):
        schedule = plan(17, 12, m)
        visible = 0
        for item in results:
            if m < item["minimum"]:
                continue
            visible += 1
            g = item["image"]
            x = list(range(17))
            out = []
            for k in range(1, 13):
                x = [g[y] for y in x]
                if k in schedule["probes"]:
                    out.append(sum(j == y for j, y in enumerate(x)))
            if decode(schedule, out) != (item["a"], item["q"]):
                raise ValueError("Wrong answer from probe plan")
        if visible != spectrum(17, 12, m)["count"]:
            raise ValueError("Wrong coverage")
        queries.append(schedule["probes"])
    return {"profiles": results, "queries": queries}


def page():
    template = (ROOT / "tools/explorer.html.in").read_text(encoding="utf-8")
    return template.replace("__DATA__", pack(model()).replace("<", "\\u003c"))


if __name__ == "__main__":
    (ROOT / "explorer.html").write_text(page(), encoding="utf-8", newline="\n")
    print("Wrote explorer.html and checked all 205 budgets on literal maps.")
