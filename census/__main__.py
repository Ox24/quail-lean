"""QUAIL entry point, also available via python -m census."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from . import __version__, goal_cli
from .cover import cover
from .domain import Task, spectrum
from .evidence import pilot, support
from .lean import check
from .probes import decode, plan
from .runtime import ROOT, compare, discover, pack, study, write
from .solve import solve


def main(prog="python -m census"):
    parser = argparse.ArgumentParser(
        prog=prog,
        description=f"QUAIL {__version__}  |  Quantifying Unique Answers in Lean",
        epilog=(f"Try  {prog} graph 4 1 1 4 4 --circle\n"
                f"Run  {prog} prove --example RankTwo  with Lean 4.19.0."),
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument("--version", action="version", version=__version__)
    sub = parser.add_subparsers(dest="action", required=True)
    goal_cli.commands(sub)
    commands = {
        "cover": "Construct a complete catalogue at a given length",
        "solve": "Find a shortest full word with a given profile",
        "probes": "Choose fixed-point queries or decode their values",
        "count": "Count distinct and shared answers from partial evidence",
        "spectrum": "List the profiles attainable at a given length",
        "discover": "Search small cycles for counterexamples to a cut rule",
        "study": "Compare the search and construction strategies",
        "pilot": "Replay the periodic deadline example",
        "audit": "Rebuild and check the Lean library and its dependencies",
        "replay": "Compare the three Python studies with the saved data",
    }
    for action, summary in commands.items():
        p = sub.add_parser(action, help=summary, description=summary)
        if action == "count":
            p.add_argument("records", type=Path, help="JSON triples [source, equality key, observation]")
        if action in ("cover", "probes", "spectrum"):
            for key in ("n", "r", "length"):
                p.add_argument(key, type=int)
        if action == "probes":
            p.add_argument("--values", nargs="*", type=int, help="Return counts in probe order")
        if action == "solve":
            for key in ("n", "r", "a", "q"):
                p.add_argument(key, type=int)
            p.add_argument("--codex", action="store_true", help="Opt in to up to two Codex CLI calls")
        if action == "discover":
            p.add_argument("--limit", type=int, default=7)
        if action in ("cover", "solve", "discover", "study", "replay"):
            p.add_argument("--jobs", type=int, default=3)
        if action in ("cover", "solve", "audit"):
            p.add_argument("--lean", default="lean" if action == "audit" else None,
                           help="Path to Lean 4.19.0")
        if action != "replay":
            p.add_argument("--out", type=Path, default=Path("runs") / (action + ".json"))
    args = parser.parse_args()
    action = args.action
    if action in ("prove", "map", "graph"):
        return goal_cli.execute(args)
    if action == "solve":
        t = Task(args.n, args.r, args.a, args.q)
        result, statement = solve(t, args.jobs, args.lean, args.codex)
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.with_suffix(".lean").write_text(statement, encoding="utf-8", newline="\n")
        print(result["assurance"], result["counts"])
        print("Minimum", result["optimum"], "word", result["winner"])
    elif action == "cover":
        result, statement = cover(args.n, args.r, args.length, args.jobs, args.lean)
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.with_suffix(".lean").write_text(statement, encoding="utf-8", newline="\n")
        print(result["assurance"], result["target"])
        print(result["rounds"])
    elif action == "probes":
        result = plan(args.n, args.r, args.length)
        if args.values is not None:
            result["decoded_a_q"] = decode(result, args.values)
        print(pack(result))
    elif action == "spectrum":
        result = spectrum(args.n, args.r, args.length)
        print(pack(result))
    elif action == "count":
        records = json.loads(args.records.read_text(encoding="utf-8"))
        if type(records) is not list or any(type(row) is not list or len(row) != 3 or
                any(type(x) is not str for x in row) for row in records):
            raise ValueError("Expected JSON triples of strings")
        result = {"rows": len(records), "pairs": sorted(support(records))}
        print(pack(result))
    elif action == "audit":
        result = check(args.lean)
        print(result["compiler"], len(result["axioms"]), "theorem checks")
    elif action == "discover":
        result = discover(args.limit, args.jobs)
        print(result["summary"])
        print("Agreement with the subsequent sharp formula", compare(result))
    elif action == "study":
        result = study(args.jobs)
        print(result["summary"])
    elif action == "pilot":
        result = pilot(json.loads((ROOT / "data/proposals.json").read_text(encoding="utf-8")))
        print(result["distinct"], "distinct,", result["shared"], "shared")
    else:
        def stored(key):
            return json.loads((ROOT / "data" / (key + ".json")).read_text(encoding="utf-8"))
        search = discover(7, args.jobs)
        for key, actual in [("discovery", search), ("study", study(args.jobs)),
                            ("pilot", pilot(stored("proposals")))]:
            if pack(actual) != pack(stored(key)):
                raise RuntimeError(f"Replay mismatch in {key}")
            print(key, "matches")
        print(compare(search), "shortest paths verified against the formula")
        return
    write(args.out, result)


def cli(prog):
    try:
        main(prog)
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
        print(error, file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    cli("python -m census")
