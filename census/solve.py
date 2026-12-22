"""Coordinate proposals, verify outputs and submit distinct valid words to Lean."""
from . import codex
from .domain import optimum, verify
from .lean import check, receipt
from .runtime import Swarm


def assess(t, candidate):
    if (type(candidate) is not list or len(candidate) > 2 * t.n * t.r
            or any(type(i) is not int or not 0 <= i < t.n for i in candidate)):
        return {"error": "Expected a bounded list of alphabet indices."}
    try:
        image = verify(t, candidate)
    except ValueError as exc:
        return {"error": str(exc), "word": candidate}
    gap = len(candidate) - optimum(t)
    if gap < 0:
        raise RuntimeError("Cost contradicts the theorem. Check the encoding.")
    return {"word": candidate, "image": list(image), "excess": gap}


def solve(t, jobs=3, lean=None, ask_codex=False):
    if t.n > 64:
        raise ValueError("The interactive runner is limited to 64 states")
    swarm = Swarm(jobs)
    catalogue, = swarm.dispatch(("catalogue", {"limit": 6}))
    models, = swarm.dispatch(("fit", {"rows": catalogue, "limit": 6}))
    policies = ["rotation", "induced", "balanced"]
    commands = [("propose", {"policy": k, "task": t.key, "theta": models["versions"][0]})
                for k in policies]
    rows = dict(zip(policies, [assess(t, w) for w in swarm.dispatch(*commands)]))
    if ask_codex:
        reason = None
        for i in range(2):
            row = assess(t, codex.propose(t, reason))
            rows[f"codex_{i+1}"] = row
            if row.get("excess") == 0:
                break
            reason = row.get("error", "Try a shorter word.")
            if "word" in row:
                reason += f" Previous word: {row['word']}."
    valid = [row for row in rows.values() if "error" not in row]
    if not valid:
        raise RuntimeError("No valid submissions")
    words = sorted({tuple(row["word"]) for row in valid}, key=lambda w: (len(w), w))
    images = {tuple(row["image"]) for row in valid}
    for row in valid:
        row["submission"] = words.index(tuple(row["word"]))
    statement = receipt([(t, list(w)) for w in words])
    result = {"task": t.key, "events": swarm.log, "proposals": rows,
              "counts": {"valid": len(valid), "words": len(words), "maps": len(images),
                         "profiles": 1}, "winner": list(words[0]),
              "optimum": optimum(t), "assurance": "Python replay"}
    if lean is not None:
        audit = check(lean, statement)
        result["assurance"] = "Lean checked"
        result["audit"] = audit
    return result, statement
