"""Translate one data-only Lean goal into a bounded search and an audited theorem."""
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess

from . import arith, codex, directed, maps, routing
from .count_routes import counted
from .domain import Task
from .kernel import Kernel
from .runtime import digest
from .solve import solve
from .tournament import circle_word


RANK_STATEMENT = (
    "∀ m : Nat, 2 ≤ m → "
    "Tournament.Strong (Tournament.order m) (Tournament.circle m) ∧ "
    "(∀ f, Tournament.Two (Tournament.order m) f → "
    "Tournament.Short (Tournament.order m) (Tournament.circle m) f) ∧ "
    "∀ E, Tournament.Strong (Tournament.order m) E → "
    "∃ f, Tournament.Two (Tournament.order m) f ∧ "
    "Tournament.Exact (Tournament.order m) E f (Tournament.order m + 1)"
)


@dataclass(frozen=True)
class Candidate:
    agent: str
    status: str
    term: str
    prelude: str = ""


@dataclass
class Search:
    goal: str
    kind: str
    modules: tuple
    proposals: list
    evidence: dict


def read_goal(path):
    path = Path(path)
    if path.suffix != ".lean" or path.stat().st_size > 8192:
        raise ValueError("Expected a Lean target file of at most 8 KiB")
    text = path.read_text(encoding="utf-8-sig")
    lines = [line.partition("--")[0].strip() for line in text.splitlines()]
    body = " ".join(line for line in lines if line)
    match = re.fullmatch(r"(?:(?:import (?:Census|Std)|open Census) )*"
                         r"def Target\s*:\s*Prop\s*:=\s*(.+)", body)
    if not match:
        raise ValueError("Expected one 'def Target : Prop := ...' after optional import Census and open Census")
    return match[1]


def canonical(goal):
    # ASCII equivalents are conveniences for the shell. Unknown text is rejected below.
    if type(goal) is not str or len(goal) > 2048:
        raise ValueError("Expected one Lean expression of at most 2048 characters")
    text = " ".join(goal.split())
    for source, dest in (("<->", "↔"), ("->", "→"), ("<=", "≤"), (">=", "≥"),
                         ("!=", "≠"), ("/\\", "∧"), ("\\/", "∨")):
        text = text.replace(source, dest)
    return re.sub(r"\b(forall|exists)\b", lambda m: "∀" if m[1] == "forall" else "∃", text)


def numbers(text):
    if not re.fullmatch(r"\[\s*[0-9]{1,3}(?:\s*,\s*[0-9]{1,3})+\s*\]", text):
        raise ValueError("Expected a nonempty zero-based map with at least two entries")
    table = [int(x) for x in text[1:-1].split(",")]
    maps.validate(table)
    return table


def arithmetic_model(f, options, jobs):
    # Model replies select a finite tactic or propose small data. No proof text is accepted.
    roles = ("Look for a small example.", "Try to falsify the goal.", "Consider a symbolic proof.")
    def ask(role):
        prompt = (f"Lean Nat goal: {f.text}. {role} Return one JSON array under key plan. "
                  "Use [0, x, ...] for concrete values of ALL the quantified variables in order "
                  "(witness for existential or counterexample for universal). Otherwise return "
                  f"[j] with one-based tactic index j from {list(options)}. No files or tools.")
        try:
            values, model = codex.request(prompt, "plan", codex.WORD)
            return {"model": model, "plan": values, "prompt_sha256": digest(prompt)}
        except (ValueError, RuntimeError, OSError, subprocess.SubprocessError) as error:
            return {"error": type(error).__name__}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        return list(pool.map(ask, roles))


def arithmetic(text, *, bound, budget, jobs, ask):
    f = arith.Parser(text).parse()
    options = arith.plans(f)
    attempts, evidence = [], {}
    if ask:
        replies = arithmetic_model(f, options, jobs)
        evidence["replies"] = replies
        for i, row in enumerate(replies):
            plan = row.get("plan")
            if type(plan) is not list or not plan or not all(type(j) is int for j in plan):
                continue
            tag = f"worker-{i+1}"
            if plan[0] == 0:
                hit = arith.ground(f, plan[1:])
                if hit:
                    attempts.append(Candidate(tag, *hit))
            elif len(plan) == 1 and 1 <= plan[0] <= len(options):
                attempts.append(Candidate(tag, "proved", list(options.values())[plan[0] - 1]))
    hit, search = arith.finite(f, bound, budget)
    evidence["enumeration"] = search
    if hit:
        attempts.append(Candidate("enumeration", *hit))
    attempts.extend(Candidate(k, "proved", v) for k, v in options.items())
    if set(f.kinds) == {"∃"} and not hit:
        attempts.append(Candidate("inconsistent", "refuted", "by\n  intro h\n  omega"))
    modules = ("Census.Residues",) if "residues" in options else ("Std",)
    return Search(f.text, "arithmetic", modules, attempts, evidence)


def propose(goal, *, jobs=3, bound=32, budget=50000, ask=False, replay=None):
    if (type(jobs) is not int or not 1 <= jobs <= 8 or type(bound) is not int
            or not 0 <= bound <= 10000 or type(budget) is not int or not 1 <= budget <= 250000):
        raise ValueError("Use 1..8 jobs, bound 0..10000 and budget 1..250000")
    text = canonical(goal)
    if ask and replay is not None:
        raise ValueError("Use one proposal source")
    if text in ("Tournament.RankTwoMinimum", RANK_STATEMENT, "Tournament.Continuation.SharpHorizon"):
        replies = routing.proposals(jobs) if ask else replay
        rows = routing.trial(replies, jobs)
        if text.endswith("SharpHorizon"):
            term = "Tournament.Continuation.sharp (" + routing.certificate(rows) + ")"
            return Search(text, "horizon", ("Census.Continuation",),
                          [Candidate("separate", "proved", term)], rows)
        proposals = [Candidate("routes", "proved", routing.certificate(rows))]
        return Search(text, "rank-two", ("Census.TourCases",), proposals, rows)
    if replay is not None:
        raise ValueError("Routing replies are only defined for the rank-two theorem")
    match = re.fullmatch(r"∃\s*w\s+k\s*,\s*Directed\.Optimum\s+(\[[^]]*\])\s+"
                         r"(\[[^]]+\])\s+w\s+k", text)
    if match:
        if ask:
            raise ValueError("This solver uses a deterministic graph search. Omit --codex.")
        edge = r"\(\s*([0-9]{1,2})\s*,\s*([0-9]{1,2})\s*\)"
        if not re.fullmatch(r"\[\s*(?:" + edge + r"(?:\s*,\s*" + edge + r")*)?\s*\]", match[1]):
            raise ValueError("List arcs as [(0,1),(1,2)]")
        arcs = [(int(i), int(j)) for i, j in re.findall(edge, match[1])]
        table = numbers(match[2]) if not re.fullmatch(r"\[\s*0\s*\]", match[2]) else [0]
        row, proof = directed.certificate(arcs, table, limit=budget)
        plans = [Candidate("backwards", *proof)] if proof else []
        return Search(text, "digraph", ("Census.Directed",), plans, row)
    if text in ("Tournament.Count.RouteTotals", "Tournament.Count.RouteCensus"):
        if ask:
            raise ValueError("Counting is deterministic. Omit --codex.")
        rows, prefix, proof = counted(text.endswith("Census"))
        return Search(text, "count-routes", ("Census.TourCount",),
                      [Candidate("backwards", "proved", proof, prefix)], {"tables": rows})
    match = re.fullmatch(r"∃\s*w\s*,\s*Optimal\s+(\d{1,2})\s+(\d{1,2})\s+(\d{1,2})\s+(\d{1,2})\s+w", text)
    if match:
        t = Task(*map(int, match.groups()))
        result, _ = solve(t, jobs=jobs, ask_codex=ask)
        proof = f"⟨{result['winner']}, verify_optimal (by decide) (by decide)⟩"
        return Search(text, "profile", ("Census.Receipt",), [Candidate("profile", "proved", proof)],
                      {"winner": result["winner"], "length": result["optimum"],
                       "counts": result["counts"], "proposals": result["proposals"]})
    match = re.fullmatch(r"∃\s*w\s*,\s*(MapCost.Best|Tournament.Routes)\s+(\[[^]]+\])"
                         r"(?:\s+(true|false))?\s+w", text)
    if match:
        if ask:
            raise ValueError("Concrete maps use the local constructor. Omit --codex.")
        table = numbers(match[2])
        if match[1] == "Tournament.Routes" and match[3] is None:
            row = circle_word(table)
            literal = "[" + ", ".join(f"({i}, {j})" for i, j in row["word"]) + "]"
            item = Candidate("expand", "proved", f"⟨{literal}, Tournament.verify_route (by decide)⟩")
            return Search(text, "circle-map", ("Census.TourReceipt",), [item], row)
        if match[1] != "MapCost.Best" or match[3] is None:
            raise ValueError("Expected a Boolean flag for MapCost.Best only")
        if len(table) > 40:
            raise ValueError("Limit Lean table certificates to 40 entries. Use 'map' for larger maps.")
        row = maps.solve_map(table, match[3] == "true")
        status = "refuted" if "obstruction" in row else "proved"
        module = "Census.MapReject" if status == "refuted" else "Census.MapCost"
        return Search(text, "fixed-map", (module,), [Candidate("lift", status, maps.proof(row))], row)
    match = re.fullmatch(r"UniversalLength\s+([0-9]{1,6})\s+([0-9]{1,6})\s+([0-9]{1,9})", text)
    if match:
        if ask:
            raise ValueError("The exact length test is deterministic. Omit --codex.")
        n, r, length = map(int, match.groups())
        if not 0 < r < n:
            raise ValueError("Use 0 < rank < size for the threshold")
        equiv = f"(p5 (n := {n}) (r := {r}) (m := {length}) (by decide) (by decide))"
        if n*r <= length:
            plan = Candidate("threshold", "proved", equiv + ".mpr (by decide)")
        else:
            plan = Candidate("threshold", "refuted",
                             f"fun h => (by decide : ¬ {n} * {r} ≤ {length}) ({equiv}.mp h)")
        return Search(text, "threshold", ("Census.Questions",), [plan], {"minimum": n*r})
    return arithmetic(text, bound=bound, budget=budget, jobs=jobs, ask=ask)


def compile_candidate(search, plan):
    imports = "\n".join("import " + name for name in search.modules)
    opened = "" if search.modules == ("Std",) else "open Census\n"
    statement = search.goal if plan.status == "proved" else f"¬ ({search.goal})"
    special = search.kind in ("count-routes", "digraph")
    heartbeats = 8000000 if search.kind != "arithmetic" else 600000
    header = (imports + "\n" + opened + f"set_option maxHeartbeats {heartbeats}\n"
              "set_option maxRecDepth 8192\n\n")
    prefix = plan.prelude + "\n" if special else ""
    if statement == RANK_STATEMENT:
        statement = ("\n  " + statement.replace(" ∧ (∀ f", " ∧\n  (∀ f")
                     .replace(" → Tournament.Short", " →\n    Tournament.Short")
                     .replace(" ∧ ∀ E", " ∧\n  ∀ E")
                     .replace(" → ∃ f", " →\n    ∃ f")
                     .replace(" ∧ Tournament.Exact", " ∧\n      Tournament.Exact"))
    term = plan.term
    assignment = (" " + term) if term.startswith("by\n") else ("\n  " + term)
    goal = "theorem censusProof :" + ("" if statement.startswith("\n") else " ") + statement
    return (header + prefix + goal + " :=" + assignment + "\n"
            "#print axioms censusProof\n")


def check_search(kernel, search, *, jobs=3, attempts=12):
    if type(attempts) is not int or not 1 <= attempts <= 32 or not 1 <= jobs <= 8:
        raise ValueError("Use 1..32 attempts and 1..8 jobs")
    deps = kernel.build(search.modules)
    report = {"goal": search.goal, "kind": search.kind, "evidence": search.evidence,
              "status": "unknown", "attempts": [], "compiler": kernel.version,
              "sources": deps}

    def check(index_item):
        index, item = index_item
        source = compile_candidate(search, item)
        try:
            audit = kernel.check(source, index)
            return {"agent": item.agent, "result": item.status}, source, audit
        except subprocess.TimeoutExpired:
            return {"agent": item.agent, "result": "timeout"}, None, None
        except (RuntimeError, ValueError) as error:
            reason = str(error).replace(str(kernel.root), ".").splitlines()[0][:240]
            return {"agent": item.agent, "result": "rejected", "detail": reason}, None, None

    # A proposal can have several sources. Identical proof texts use one compiler pass.
    candidates, seen = [], set()
    for item in search.proposals:
        key = (item.status, item.term)
        if key not in seen:
            candidates.append(item)
            seen.add(key)
    todo = list(enumerate(candidates[:attempts]))
    for offset in range(0, len(todo), jobs):
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            checked = list(pool.map(check, todo[offset:offset+jobs]))
        report["attempts"].extend(row for row, _, _ in checked)
        accepted = [(row, text, audit) for row, text, audit in checked if audit is not None]
        if accepted:
            if len({row["result"] for row, _, _ in accepted}) != 1:
                raise RuntimeError("Inconsistent checked goals. Examine the environment.")
            row, source, audit = accepted[0]
            report.update(status=row["result"], selected=row["agent"], audit=audit)
            return report, source
    return report, None


def prove(goal, *, lean="lean", jobs=3, timeout=120, attempts=12, bound=32, budget=50000,
          ask=False, replay=None):
    if type(timeout) is not int or not 1 <= timeout <= 600:
        raise ValueError("Set --timeout in 1..600 seconds per Lean process")
    with Kernel(lean, timeout) as kernel:
        search = propose(goal, jobs=jobs, bound=bound, budget=budget, ask=ask, replay=replay)
        return check_search(kernel, search, jobs=jobs, attempts=attempts)
