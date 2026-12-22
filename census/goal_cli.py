"""CLI commands for goal-driven proofs and fixed-map construction."""
from pathlib import Path
import json

from .goals import prove, read_goal
from .maps import prescribe, solve_map
from .runtime import ROOT, write


def commands(sub):
    p = sub.add_parser("prove", help="Find a Lean proof or a checked counterexample")
    source = p.add_mutually_exclusive_group(required=True)
    source.add_argument("goal", nargs="?", help="Lean proposition (in shell quotes)")
    source.add_argument("--file", type=Path, help="Lean file declaring def Target : Prop := ...")
    source.add_argument("--example", choices=sorted(p.stem for p in (ROOT / "examples/goals").glob("*.lean")),
                        help="Use a bundled example")
    p.add_argument("--lean", default="lean", help="Lean 4.19.0 executable")
    workers = p.add_mutually_exclusive_group()
    workers.add_argument("--codex", action="store_true", help="Send mathematical tasks to read-only Codex workers")
    workers.add_argument("--replay", type=Path, help="Saved tournament worker replies (JSON)")
    p.add_argument("--jobs", type=int, default=3, help="Concurrent checks, 1..8")
    p.add_argument("--attempts", type=int, default=12, help="Maximum distinct candidate proofs, 1..32")
    p.add_argument("--timeout", type=int, default=120, help="Seconds per Lean process, 1..600")
    p.add_argument("--bound", type=int, default=32, help="Largest integer tried in bounded enumeration")
    p.add_argument("--budget", type=int, default=50000, help="Limit on enumerated tuples")
    p.add_argument("--out", type=Path, default=Path("runs/goal.json"), help="JSON trace path")
    p = sub.add_parser("map", help="Minimize every letter count for a fixed cycle map")
    p.add_argument("table", nargs="+", type=int, help="Output for each input, starting at zero")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--full", action="store_true", help="Require every letter")
    mode.add_argument("--counts", nargs="+", type=int, help="Require these exact multiplicities")
    p.add_argument("--out", type=Path, default=Path("runs/map.json"))


def execute(args):
    if args.out.suffix != ".json":
        raise ValueError("Choose a .json output path")
    if args.action == "map":
        row = (prescribe(args.table, args.counts) if args.counts is not None
               else solve_map(args.table, args.full))
        write(args.out, row)
        print("Python construction")
        if "word" in row:
            print("Length", row["length"], "counts", row["counts"])
            if row["length"] <= 120:
                print("Word", row["word"])
        else:
            print("Infeasible", row.get("obstruction", row))
        print("Report", args.out)
        return
    if args.example:
        args.file = ROOT / "examples/goals" / (args.example + ".lean")
    goal = read_goal(args.file) if args.file else args.goal
    replies = None
    if args.replay:
        if args.replay.stat().st_size > 256000:
            raise ValueError("Replay file too large")
        replies = json.loads(args.replay.read_text(encoding="utf-8"))
        if type(replies) is not dict or not all(type(v) is dict for v in replies.values()):
            raise ValueError("Expected replay records by puzzle")
    proof_file = args.out.with_suffix(".lean")
    if ((args.file and args.file.resolve() == proof_file.resolve()) or
            (args.replay and args.replay.resolve() == args.out.resolve())):
        raise ValueError("Use a different output path from the input")
    report, source = prove(goal, lean=args.lean, jobs=args.jobs, timeout=args.timeout,
                           attempts=args.attempts, bound=args.bound, budget=args.budget,
                           ask=args.codex, replay=replies)
    if source is not None:
        proof_file.parent.mkdir(parents=True, exist_ok=True)
        proof_file.write_text(source, encoding="utf-8", newline="\n")
        report["proof_file"] = proof_file.name
    write(args.out, report)
    print("Status", report["status"], "|", report["kind"])
    if source is None:
        print("No checked proof or refutation. No proof file written for this run.")
        print("Report", args.out)
        raise SystemExit(3)
    print("Verified", report["selected"], "|", proof_file)
    print("Report", args.out)
