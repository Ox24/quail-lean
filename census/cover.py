"""Ask for every affordable profile. Repair only the missing ones."""
from .domain import Task, spectrum, verify
from .lean import check
from .runtime import Swarm
from .solve import assess


def certificate(n, r, length, rows):
    fields = [n, r, length] + [v for a, q, word in rows for v in (a, q, *word)]
    if not all(type(x) is int and x >= 0 for x in fields):
        raise ValueError("Receipts accept natural numbers only")
    literals = [f"(({a},{q}),{word})" for a, q, word in rows]
    return ("import Census.Catalogue\nopen Census.Catalogue\n"
            "set_option maxHeartbeats 8000000\nset_option maxRecDepth 8192\n\n"
            "def representatives : List Row := [\n  " + ",\n  ".join(literals) + "]\n\n"
            f"theorem catalogue : Complete {n} {r} {length} representatives :=\n"
            "  certify (by decide)\n#print axioms catalogue\n")


def cover(n, r, length, jobs=3, lean=None):
    if n > 64 or length > 4096:
        raise ValueError("The catalogue runner supports up to 64 states and length 4096")
    target = spectrum(n, r, length)
    tasks = [Task(n, r, a, q)
             for q, cap in enumerate(target["quotas_by_period_from_1"], 1)
             for a in range(1, cap + 1)]
    swarm = Swarm(jobs)
    chosen, proposals, rounds = {}, {}, []
    if tasks:
        training, = swarm.dispatch(("catalogue", {"limit": 6}))
        model, = swarm.dispatch(("fit", {"rows": training, "limit": 6}))
        theta = model["versions"][0]
    for policies in (["rotation", "induced"], ["balanced"]):
        missing = [t for t in tasks if t not in chosen]
        if not missing:
            break
        work = {"grid": [t.key for t in missing], "theta": theta}
        submissions = swarm.dispatch(*[("submit", dict(work, policy=p)) for p in policies])
        for p, words in zip(policies, submissions, strict=True):
            records = []
            for t, w in zip(missing, words, strict=True):
                row = assess(t, w)
                records.append({"code": [t.a, t.q], **row})
                if "error" in row or len(w) > length:
                    continue
                rank = (len(w), w, p)
                if t not in chosen or rank < chosen[t]:
                    chosen[t] = rank
            proposals[p] = records
        rounds.append({"policies": policies, "requested_per_policy": len(missing),
                       "covered": len(chosen),
                       "missing": [[t.a, t.q] for t in tasks if t not in chosen]})
    if len(chosen) != target["count"]:
        raise RuntimeError("Incomplete catalogue")
    rows = []
    for t in tasks:
        size, word, _ = chosen[t]
        padded = [word[0]] * (length - size) + word
        if verify(t, padded) != verify(t, word):
            raise RuntimeError("Padding changed a map")
        rows.append((t.a, t.q, padded))
    statement = certificate(n, r, length, rows)
    result = {"target": target, "rounds": rounds, "events": swarm.log, "proposals": proposals,
              "rows": rows, "sources": [chosen[t][2] for t in tasks],
              "assurance": "Python replay"}
    if lean is not None:
        result["audit"] = check(lean, statement)
        result["assurance"] = "Lean checked"
    return result, statement
