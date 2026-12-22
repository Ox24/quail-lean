"""Small, deterministic workers. Run one request per process over JSON."""
from collections import deque
import json
import sys

from .domain import Task, balanced, canonical, expand, optimum, signature, tasks, verify
from .model import catalogue, fit, predict


def constructor(n):
    return [{"task": t.key, "word": expand(t, *canonical(t))} for t in tasks(n)]


def breadth(n):
    # No assumed spectrum or target count in this search. Exhaust the state graph.
    if not 2 <= n <= 8:
        raise ValueError("Breadth-first search supports 2..8")
    initial = (bytes(range(n)), 0)
    todo, prior = deque([initial]), {initial: None}
    answers = {}
    letters = [bytes.maketrans(bytes([i]), bytes([(i + 1) % n])) for i in range(n)]
    while todo:
        current = todo.popleft()
        image, mask = current
        if mask == (1 << n) - 1:
            key = (n, *signature(image))
            if key not in answers:
                back, trace = current, []
                while back != initial:
                    back, i = prior[back]
                    trace.append(i)
                answers[key] = trace[::-1]
        for i, tr in enumerate(letters):
            target = (image.translate(tr), mask | (1 << i))
            if target not in prior:
                prior[target] = current, i
                todo.append(target)
    return {"states": len(prior),
            "answers": [{"task": t, "word": w} for t, w in sorted(answers.items())]}


def critic(candidates, shortest):
    def checked(rows):
        table = {}
        for row in rows:
            t = Task(*row["task"])
            if t in table:
                raise ValueError("Ambiguous key")
            verify(t, row["word"])
            table[t] = row["word"]
        return table
    a, b = checked(candidates), checked(shortest)
    if a.keys() != b.keys():
        raise ValueError("Spectrum disagreement")
    gaps = []
    for t in sorted(a):
        gap = len(a[t]) - len(b[t])
        if gap < 0:
            raise ValueError("Search missed a shorter witness")
        if gap:
            gaps.append({"task": t.key, "gap": gap, "cut": a[t], "alternative": b[t]})
    return {"compared": len(a), "strict": len(gaps), "first": gaps[0] if gaps else None,
            "max_gap": max((row["gap"] for row in gaps), default=0)}


def propose(policy, task, theta=None):
    t = Task(*task)
    if policy == "balanced":
        return balanced(t)
    if policy == "induced":
        return expand(t, *predict(theta, t.r, t.a, t.q))
    if policy == "rotation":
        return expand(t, (t.r - 1) // t.q, t.r)
    raise ValueError(f"Unknown policy {policy}")


def submit(policy, grid, theta):
    return [propose(policy, task, theta) for task in grid]


def panel(policy, grid, theta):
    rows = []
    for task in grid:
        t = Task(*task)
        w = propose(policy, task, theta)
        try:
            verify(t, w)
        except ValueError as exc:
            rows.append([*task, len(w), None, str(exc)])
            continue
        rows.append([*task, len(w), len(w) - optimum(t), None])
    return rows


ROLES = {"constructor": constructor, "breadth": breadth, "critic": critic,
         "catalogue": catalogue, "fit": fit, "propose": propose, "panel": panel, "submit": submit}


def main():
    request = json.load(sys.stdin)
    response = ROLES[request["role"]](**request["payload"])
    json.dump(response, sys.stdout, separators=(",", ":"), allow_nan=False)


if __name__ == "__main__":
    main()
