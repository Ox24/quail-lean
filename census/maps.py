"""Clockwise words realizing one prescribed map, with or without full support."""
from collections import Counter, deque


def validate(table):
    if (type(table) not in (list, tuple) or not 2 <= len(table) <= 512 or
            any(type(x) is not int or not 0 <= x < len(table) for x in table)):
        raise ValueError("Use 2..512 zero-based integer entries in the state range")


def trace(n, word):
    """Suffix action and advance count for all inputs in O(n + length)."""
    final, moves = list(range(n)), [0] * n
    for i in reversed(word):
        if type(i) is not int or not 0 <= i < n:
            raise ValueError("Letter outside the cycle")
        successor = (i + 1) % n
        final[i], moves[i] = final[successor], moves[successor] + 1
    return final, moves


def obstruction(table):
    validate(table)
    n = len(table)
    if all(table[i] != table[i - 1] for i in range(n)):
        return {"reason": "no adjacent collision", "indices": [0, 0]}
    drops = [i for i in range(n) if table[i] > table[(i + 1) % n]]
    if len(drops) >= 2:
        return {"reason": "two cyclic descents", "indices": drops[:2]}
    return None


def route(n, starts, targets):
    """Move any unfinished representative with free space ahead of it."""
    pos, r = starts.copy(), len(starts)
    queue = deque(range(r))
    word = []
    while queue:
        i = queue.popleft()
        if pos[i] == targets[i]:
            continue
        after = pos[i + 1] if i + 1 < r else pos[0] + n
        if pos[i] + 1 < after:
            word.append(pos[i] % n)
            pos[i] += 1
            queue.extend((i, (i - 1) % r))
    if pos != targets:
        raise ArithmeticError("Blocked route")
    return word


def solve_map(table, full=False):
    """Return a simultaneous minimizer for every letter price, or an obstruction."""
    if type(full) is not bool:
        raise ValueError("Expected a Boolean full-support flag")
    bad = obstruction(table)
    table, n = list(table), len(table)
    spec = {"table": table, "full": full, "rank": len(set(table))}
    if bad:
        return {**spec, "obstruction": bad}
    starts = [i for i in range(n) if table[i] != table[i - 1]]
    if not starts:
        b = table[0]
        word = ([b] if full else []) + [(b + i) % n for i in range(1, n)]
        ends, targets = [], []
    else:
        ends = [i - 1 for i in starts[1:]] + [starts[0] + n - 1]
        targets = []
        lap = 0
        for i in starts:
            if targets and table[i] + lap <= targets[-1]:
                lap += n
            targets.append(table[i] + lap)
        if targets[-1] >= targets[0] + n or len(starts) >= n:
            raise ArithmeticError("Violates the one-turn bound")
        deficit = max(e + int(full) - t for e, t in zip(ends, targets, strict=True))
        lift = -(-deficit // n) * n
        targets = [t + lift for t in targets]
        word = route(n, starts, targets)
    final, moves = trace(n, word)
    counts = Counter(word)
    if (not word or final != table or (full and len(counts) != n) or
            (starts and (sum(moves[i] for i in starts) != len(word)
                         or min(moves) >= n + int(full)))):
        raise ArithmeticError("Bad fixed-map certificate")
    return {**spec, "starts": starts, "ends": ends, "targets": targets,
            "moves": moves, "word": word, "length": len(word),
            "counts": [counts[i] for i in range(n)]}


def prescribe(table, wanted):
    """Realize exact multiplicities by inflating a word on the right support."""
    validate(table)
    n = len(table)
    if (type(wanted) not in (list, tuple) or len(wanted) != n or
            any(type(x) is not int or x < 0 for x in wanted) or sum(wanted) > 1_000_000):
        raise ValueError("Expected one natural count per site, at most 1000000 moves")
    base = solve_map(table, all(wanted))
    if "obstruction" in base:
        return {**base, "possible": False}
    for i, (c, d) in enumerate(zip(base["counts"], wanted, strict=True)):
        if c > d or (c == 0 and d > 0):
            return {"possible": False, "site": i, "required": c, "requested": d,
                    "reason": "below the minimum" if c > d else "support must be full"}
    out, seen = [], set()
    for i in base["word"]:
        if i not in seen:
            out.extend([i] * (wanted[i] - base["counts"][i]))
            seen.add(i)
        out.append(i)
    if trace(n, out)[0] != list(table):
        raise ArithmeticError("Inflation changed the action")
    return {"possible": True, "counts": list(wanted), "length": len(out), "word": out}


def proof(result):
    if "obstruction" in result:
        i, j = result["obstruction"]["indices"]
        return f"MapCost.disprove (i := {i}) (j := {j}) (by decide)"
    return (f"⟨{result['word']}, MapCost.verify_map "
            f"(xs := {result['starts']}) (by decide)⟩")
