"""Backwards shortest-word search on a caller-supplied digraph.

Each nonzero entry is an output label plus one. Prepending an arc copies
one slot. A state missing a required label can never reach the goal.
"""
from functools import lru_cache


def task(arcs, table):
    n = len(table)
    if (not 1 <= n <= 63 or any(type(i) is not int or i not in range(n) for i in table)):
        raise ValueError("Use a zero-based table on 1..63 sites")
    if len(arcs) > n * n:
        raise ValueError("Too many arcs")
    if any(not isinstance(e, (list, tuple)) or len(e) != 2 or
           any(type(i) is not int or i not in range(n) for i in e) for e in arcs):
        raise ValueError("Every arc needs two in-range endpoints")
    edges = [tuple(e) for e in arcs]
    if len(set(edges)) != len(edges):
        raise ValueError("List each allowed arc once")
    labels = set(table)
    initial = bytes(i + 1 if i in labels else 0 for i in range(n))
    target = bytes(i + 1 for i in table)
    return edges, initial, target


def pull(state, arc):
    i, j = arc
    if state[i] == state[j]:
        return state
    return state[:i] + state[j:j+1] + state[i+1:]


def search(arcs, table, limit=50000, *, keep=False):
    """Stop only after completing the first successful level or reaching a limit."""
    if type(limit) is not int or not 1 <= limit <= 500000:
        raise ValueError("Set the state limit to 1..500000")
    edges, init, goal = task(arcs, table)
    labels = frozenset(goal)
    layer = {init: 1}
    parent = {init: None}
    widths = []
    transitions = 0

    def result(status, **extra):
        data = {"status": status, "arcs": edges, "table": list(table), "limit": limit,
                "widths": widths, "states": len(parent), "transitions": transitions, **extra}
        if keep and status == "unreachable":
            data["closure"] = [list(s) for s in parent]
        return data

    while layer:
        widths.append(len(layer))
        if goal in layer:
            w, x = [], goal
            while x != init:
                edge, x = parent[x]
                w.append(edge)
            state = list(range(len(table)))
            for i, j in w:
                state = [j if y == i else y for y in state]
            if state != list(table) or len(w) != len(widths) - 1:
                raise ArithmeticError("Forward replay failed")
            return result("found", length=len(w), word=w, count=layer[goal])
        nxt = {}
        for state, mult in layer.items():
            for e in edges:
                transitions += 1
                child = pull(state, e)
                if child in nxt:
                    nxt[child] += mult
                elif child not in parent and labels.issubset(child):
                    if len(parent) == limit:
                        return result("unknown", reason="state limit")
                    parent[child] = (e, state)
                    nxt[child] = mult
        layer = nxt
    return result("unreachable")


class ProofLimit(Exception):
    """The search result can still be inspected even without a proof."""


def branch(edges):
    args = " ".join(f"c{k}" for k in range(len(edges)))
    inputs = [f"    (h{k} : Node edges finalState (pull s {e}) k c{k})"
              for k, e in enumerate(edges)]
    total, row = "0", "tail_nil"
    for i in reversed(range(len(edges))):
        total = f"(c{i}+{total})"
        row = f"tail_cons (e:={edges[i]}) (es:={edges[i+1:]}) h{i}\n      ({row}) (by decide)"
    return (f"private theorem advance (s : State) (k : Nat) {{{args} : Nat}}\n"
            + "\n".join(inputs) + f"\n    (ne : s ≠ finalState) :\n"
            f"    Node edges finalState s (k+1) {total} :=\n  branch ne ("
            + row + ")\n")


def certificate(arcs, table, *, limit=50000, nodes=2000):
    """Proofs use the backward recurrence, independently of BFS distances."""
    edges, init, target = task(arcs, table)
    if len(edges) > 24 or len(table) > 12:
        raise ValueError("Use at most 12 sites and 24 arcs for Lean. Use graph for larger inputs.")
    row = search(edges, table, limit, keep=True)
    if row["status"] == "unknown":
        return row, None
    if row["status"] == "unreachable":
        closure = row.pop("closure")
        if len(closure) > 96:
            row["proof_limit"] = "closure larger than 96 states"
            return row, None
        return row, ("refuted", f"Directed.exclude (by decide) {closure} (by decide +kernel)", "")
    if row["length"] > 80:
        row["proof_limit"] = "more than 80 steps"
        return row, None

    labels = frozenset(target)
    declarations = ["open Census.Directed\n",
                    f"private def edges : Tournament.Word := {edges}\n",
                    f"private def finalState : State := {list(target)}\n"]
    if row["length"]:
        declarations.append(branch(edges))

    @lru_cache(maxsize=None)
    def visit(s, k):
        absent = labels.difference(s)
        if sum(a != b for a, b in zip(s, target, strict=True)) > k:
            value, proof = 0, "Directed.none (by decide)"
        elif absent:
            value, proof = 0, f"dead {min(absent)} (by decide)"
        elif k == 0:
            value, proof = 1, "zero rfl"
        else:
            if s == target:
                raise ArithmeticError("A shorter proof branch exists")
            children = [visit(pull(s, e), k - 1) for e in edges]
            value = sum(v for v, _ in children)
            proof = f"advance {list(s)} {k-1} " + " ".join(t for _, t in children) + " (by decide)"
        if len(declarations) >= nodes + 4:
            raise ProofLimit
        label = f"node{len(declarations)}"
        declarations.append(f"private theorem {label} : Node edges finalState {list(s)} {k} {value} :=\n"
                            f"  {proof}\n")
        return value, label

    try:
        count, last = visit(init, row["length"])
    except ProofLimit:
        row["proof_limit"] = f"more than {nodes} subproblems"
        return row, None
    if count != row["count"]:
        raise ArithmeticError("Independent count mismatch")
    row["proof_nodes"] = visit.cache_info().currsize
    term = f"⟨{row['word']}, {count}, Directed.receipt (by decide) (by decide) {last}⟩"
    return row, ("proved", term, "\n".join(declarations))
