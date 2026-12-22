"""Recompute the evidence without contacting a model. Add --lean lean to rebuild all proofs."""
import argparse
import json
from hashlib import sha256
from pathlib import Path
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from census.cover import cover
from census.domain import Task, optimum, verify
from census.evidence import pilot
from census.lean import check, pilot_sync, read, receipt
from census.runtime import compare, digest, discover, pack, study, write
from census.solve import solve
from census.swarm import analyze, make_prompt
from tools.check_probes import study as probe_study
from tools.check_maps import study as map_study
from tools.check_continuations import study as continuation_study
from tools.check_tournaments import study as tour_study
from tools.check_goals import tasks as goal_tasks
from census.goals import compile_candidate
from census.kernel import closure
from census.routing import trial as route_trial
from tools.verify_evidence import archived


def saved(key):
    return json.loads(read(ROOT / "data" / (key+".json")))


def equal(key, left, right):
    if pack(left) != pack(right):
        raise ValueError(f"{key} does not match the archive")
    print(key, "matches", flush=True)


def body(record):
    return {k: v for k, v in record.items() if k not in ("audit", "assurance")}


def reconstruct(jobs=3):
    pilot_sync()
    batches = {}
    for key, n in (("discovery", 7), ("extension", 8)):
        search = discover(n, jobs)
        equal(key, search, saved(key))
        print(compare(search), "minima agree", flush=True)
    equal("study", study(jobs), saved("study"))
    equal("pilot", pilot(saved("proposals")), saved("pilot"))
    equal("probes", probe_study(), saved("probes"))

    for name in ("worked", "live"):
        run = saved(name)
        supplied = [v["word"] for k, v in run["proposals"].items() if k.startswith("codex_")]
        # Return the archived array on the hosted path. Extra calls fail closed.
        with patch("census.codex.propose", side_effect=supplied) as replay:
            result, text = solve(Task(*run["task"]), jobs, ask_codex=bool(supplied))
            if replay.call_count != len(supplied):
                raise ValueError("Inconsistent hosted call count")
        equal(name, body(result), body(run))
        batches[name] = text
    for name, task in (("cover", (7,5,15)), ("large", (17,12,60))):
        result, text = cover(*task, jobs=jobs)
        equal(name, body(result), body(saved(name)))
        batches[name] = text
    for name, task in (("swarm", (7,5,15)), ("stress", (17,12,60))):
        prompt = make_prompt(*task)
        equal(name+" prompt", prompt, read(ROOT / "data" / (name+"-prompt.txt")).strip())
        result, text = analyze(*task, saved(name+".replies"))
        result["prompt_sha256"] = digest(prompt)
        equal(name, result, body(saved(name)))
        batches[name] = text

    rows = archived()
    batches["word-audit"] = receipt(rows)
    totals = [len(rows), sum(len(w) == optimum(t) for t,w in rows),
              len({(t, tuple(w)) for t,w in rows}),
              len({(t, tuple(w)) for t,w in rows if len(w) == optimum(t)}),
              len({(t, verify(t,w)) for t,w in rows}), len({t for t,w in rows})]
    equal("word totals", totals, [302,269,229,198,199,99])
    equal("fixed-map sweep", map_study(), saved("maps"))
    equal("continuation sweep", continuation_study(), saved("continuations"))
    equal("route proposals", route_trial(saved("routing.replies")), saved("routing"))
    equal("tournament sweep", tour_study(), saved("tournaments"))
    for name, search in goal_tasks():
        path = "goals/" + name
        archive = saved(path)
        expected = {key: sha256(value.encode()).hexdigest()
                    for key, value in closure(search.modules).items()}
        equal(path, [search.goal, search.kind, search.evidence, expected],
              [archive["goal"], archive["kind"], archive["evidence"], archive["sources"]])
        if name == "BeyondBound":
            if archive["status"] != "unknown" or "audit" in archive:
                raise ValueError("Unexpected claim for the bounded search")
            continue
        selected = next(row for row in search.proposals if row.agent == archive["selected"])
        if selected.status != archive["status"]:
            raise ValueError("Changed conclusion for " + name)
        batches[path] = compile_candidate(search, selected)
    for name, source in batches.items():
        archive = saved(name)
        audit = archive.get("audit", archive)
        if source != read(ROOT / "data" / (name+".lean")):
            raise ValueError("Different receipt for "+name)
        if sha256(source.encode()).hexdigest() != audit["submitted_sha256"]:
            raise ValueError("Wrong receipt digest for "+name)
    current = saved("lean-audit")
    sources = {p.relative_to(ROOT / "lean").as_posix(): sha256(read(p).encode()).hexdigest()
               for p in (ROOT / "lean").rglob("*.lean")}
    equal("Lean source digests", sources, current["sources"])
    return batches


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", help="Path to Lean 4.19.0 for a full kernel replay")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--out", type=Path, default=ROOT / "runs/reproduction.json")
    args = parser.parse_args()
    batches = reconstruct(args.jobs)
    print("All recorded data and generated Lean receipts agree.", flush=True)
    if args.lean:
        result = check(args.lean, batches=batches)
        equal("library dependencies", result["axioms"], saved("lean-audit")["axioms"])
        for name, actual in result["batches"].items():
            record = saved(name)
            old = record.get("audit", record)
            equal(name+" dependencies", actual["submissions"], old["submissions"])
        write(args.out, result)
        print("Kernel replay completed.")
    else:
        print("Python only. Use --lean lean to check the proofs.")


if __name__ == "__main__":
    main()
