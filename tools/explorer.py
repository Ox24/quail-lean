"""Generate the three self-contained interactive examples."""
from base64 import b64encode
from itertools import product
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from census import __version__
from census.domain import Task, balanced, canonical, expand, optimum, spectrum, tasks, verify
from census.probes import decode, plan
from census.runtime import pack
from census.maps import solve_map
from census.tournament import circle_word
from census.directed import search as directed_search
from tools.check_tournaments import distances, targets, verify as verify_route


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


def interactive():
    plans = json.loads((ROOT / "data/routing.replies.json").read_text(encoding="utf-8"))
    words = {k: v["word"] for k, v in plans.items()}
    arcs = [(x, (x+d) % 5) for x in range(5) for d in (1, 2)]
    minimum = distances(5, arcs)
    routes = {}
    for table in targets(5):
        shortest = directed_search(arcs, table)
        if shortest["length"] != minimum[table]:
            raise ArithmeticError("Forward and backward distances disagree")
        row = {"best": minimum[table], "count": shortest["count"]}
        for key, chosen in (("local", None), ("worker", words)):
            result = circle_word(table, chosen)
            if chosen and result["case"] == "direct":
                continue
            verify_route(5, table, result)
            row[key] = {k: result[k] for k in ("roots", "case", "seeds", "prefix", "suffix")}
        routes["".join(map(str, table))] = row
    if len(routes) != 300 or sum(row["best"] == 6 for row in routes.values()) != 50:
        raise ValueError("Unexpected distance histogram")
    maps = {}
    for n in (3, 4):
        for table in product(range(n), repeat=n):
            base = solve_map(table)
            if "obstruction" in base:
                row = {"error": base["obstruction"]}
            else:
                full = solve_map(table, full=True)
                row = {"any": base["word"], "all": full["word"]}
            maps["".join(map(str, table))] = row
    return {"routes": routes, "maps": maps}


def page():
    template = (ROOT / "tools/explorer.html.in").read_text(encoding="utf-8")
    for suffix in ("html", "css", "js"):
        content = (ROOT / f"tools/demo.{suffix}").read_text(encoding="utf-8")
        template = template.replace(f"__DEMO_{suffix.upper()}__", content)
    for key, name in (("ICON", "icon"), ("LOCKUP", "quail"), ("SPIRAL", "spiral")):
        svg = (ROOT / f"brand/{name}.svg").read_bytes().replace(b"\r\n", b"\n")
        uri = "data:image/svg+xml;base64," + b64encode(svg).decode("ascii")
        template = template.replace(f"__{key}__", uri)
    template = template.replace("__VERSION__", __version__)
    return template.replace("__DATA__", pack({**model(), **interactive()}).replace("<", "\\u003c"))


if __name__ == "__main__":
    (ROOT / "explorer.html").write_text(page(), encoding="utf-8", newline="\n")
    print("Wrote 300 tournament targets, 283 cycle tables and 205 budgets.")
