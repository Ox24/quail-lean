"""Generate a small proof for each distinct subproblem of backward counting."""
from functools import lru_cache

from .routing import PUZZLES


def step_lemma(puzzle, name):
    """Specialize one expansion rule. No model-provided text enters this code."""
    terms, args, hyps = [], [], []
    for i, (a, b) in enumerate(puzzle.arcs):
        term = f"tree {name} (d+1) k (pull s ({a},{b}))"
        terms.append(term)
        args.append(f"v{i}")
        hyps.append(f"    (h{i} : {term} = v{i})")
    indent = "\n    "
    return (f"private theorem branch_{name} (s : State) (d k : Nat) "
            f"{{{' '.join(args)} total : Nat}}\n" + "\n".join(hyps) +
            f"\n    (eq : credit {name} d s + [{', '.join(args)}].sum = total) :\n"
            f"    tree {name} d (k+1) s = total := by\n  rw [tree]\n"
            f"  change credit {name} d s + [" + ("," + indent).join(terms) + "].sum = total\n"
            "  rw [" + ", ".join(f"h{i}" for i in range(len(terms))) + "]\n  exact eq\n")


def count_puzzle(p, name, effects=False):
    target = p.targets
    labels = set(target)
    seed = tuple(x + 1 if x in labels else 0 for x in range(len(target)))
    rows = [step_lemma(p, name)]
    horizon = len(target) + 1

    @lru_cache(maxsize=None)
    def visit(d, state):
        k = horizon - d
        hit = [i for i, val in enumerate(state) if val == target[i] + 1]
        answer = int(hit[:2] == [0, 1] and d <= len(hit) + 1)
        if not k:
            return answer, None
        children = [visit(d + 1, state[:i] + (state[j],) + state[i + 1:]) for i, j in p.arcs]
        answer += sum(c for c, _ in children)
        label = f"{name}_{len(rows)}"
        statement = f"private theorem {label} : tree {name} {d} {k} {list(state)} = {answer} :=\n  "
        if k == 1:
            proof = "by decide"
        else:
            proof = (f"branch_{name} {list(state)} {d} {k-1} " +
                     " ".join(child for _, child in children) + " (by decide)")
        rows.append(statement + proof + "\n")
        return answer, label

    total, root = visit(0, seed)
    rows.append(f"private theorem total_{name} : amount {name} = {total} := by\n"
                f"  rw [amount,volume_eq (p:={name}) (by decide)]\n  exact {root}\n")
    stats = {"case": p.name, "words": total, "subproblems": visit.cache_info().currsize,
             "lemmas": len(rows) - 2}
    if effects:
        words = []
        actions = set()

        def collect(d, state, suffix):
            if visit(d, state)[0] == 0:
                return
            hit = p.assess(suffix)
            if hit["valid"]:
                words.append([p.arcs[i] for i in suffix])
                actions.add(tuple(hit["final"]))
            if d < horizon:
                for k, (i, j) in enumerate(p.arcs):
                    collect(d + 1, state[:i] + (state[j],) + state[i + 1:], [k] + suffix)

        collect(0, seed, [])
        if len(words) != total or len(actions) != 2:
            raise ArithmeticError("Unexpected action census")
        x, y = sorted(actions)
        stats["effects"] = [list(x), list(y)]
        def code(w):
            value = 1
            for i, j in reversed(w):
                value = 25 * value + 5 * i + j
            return value
        words.sort(key=code)
        literal = ",\n  ".join(str(w) for w in words)
        rows.append(f"private def words_{name} : List Tournament.Word := [\n  {literal}]\n")
        rows.append(f"private theorem pair_{name} : TwoActions {name} :=\n"
                    f"  effects words_{name} {list(x)} {list(y)} total_{name} rfl (by decide +kernel)\n")
    return stats, "\n".join(rows)


def counted(effects=False):
    names = ("backToRoot", "sameSite", "distinctSites")
    runs = [count_puzzle(p, name, effects) for p, name in zip(PUZZLES, names, strict=True)]
    source = "open Census.Tournament Census.Tournament.Count\n\n" + "\n".join(s for _, s in runs)
    term = "Tournament.Count.totals " + " ".join(f"total_{name}" for name in names)
    if effects:
        term = "⟨" + term + ", " + ", ".join(f"pair_{n}" for n in names) + "⟩"
    return [r for r, _ in runs], source, term
