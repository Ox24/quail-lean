"""Rebuild the archived goal suite, with optional interactive search trials."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from census.goals import Kernel, check_search, compile_candidate, propose, read_goal
from census.runtime import write


def tasks():
    archive = json.loads((ROOT / "data/routing.replies.json").read_text(encoding="utf-8"))
    order = ("RankTwo", "RankTwoReplay", "FixedMap", "Triangle", "TwoDrops", "CircleFive",
             "Threshold", "Profile", "Residues", "Power", "Witness", "Counterexample",
             "Impossible", "Dependent", "BeyondBound", "Recovered", "Horizon",
             "Shortest", "Diamond", "NoPath", "CountRoutes")
    for name in order:
        replay = archive if name == "RankTwoReplay" else None
        file = {"RankTwoReplay": "RankTwo", "Recovered": "BeyondBound"}.get(name, name)
        goal = read_goal(ROOT / f"examples/goals/{file}.lean")
        yield name, propose(goal, replay=replay, bound=49 if name == "Recovered" else 32)


def run(lean, out):
    with Kernel(lean, timeout=360) as kernel:
        for name, search in tasks():
            print("Testing", name, flush=True)
            result, source = check_search(kernel, search)
            print(result["status"], result.get("selected"), flush=True)
            write(out / (name + ".json"), result)
            if source:
                (out / (name + ".lean")).write_text(source, encoding="utf-8", newline="\n")
            elif name != "BeyondBound":
                print(result["attempts"][:2], flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--out", type=Path, default=ROOT / "runs/goals")
    args = parser.parse_args()
    run(args.lean, args.out)
