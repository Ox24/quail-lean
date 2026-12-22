"""Construct short rank-two words on odd circulant tournaments."""
from collections import deque
from functools import lru_cache

from .routing import PUZZLES


def edge(n, x, y):
    return 0 < (y - x) % n <= n // 2


def action(n, word):
    result = list(range(n))
    for i, j in reversed(word):
        if not (0 <= i < n and 0 <= j < n and edge(n, i, j)):
            raise ValueError(f"Invalid arc {(i, j)}")
        result[i] = result[j]
    return result


@lru_cache(maxsize=16384)
def roots(n, group):
    """Vertices reachable by all inputs of one colour, using only that colour."""
    out = []
    for root in group:
        known = {root}
        pending = [root]
        while pending:
            j = pending.pop()
            for i in group:
                if i not in known and edge(n, i, j):
                    known.add(i)
                    pending.append(i)
        if len(known) == len(group):
            out.append(root)
    if not out:
        raise ArithmeticError("Empty sink component")
    return tuple(out)


@lru_cache(maxsize=32768)
def pair_path(n, x, y, a, b):
    """Shortest route of two distinct tokens, never merging them."""
    frontier = deque([((x, y), ())])
    seen = {(x, y)}
    while frontier:
        state, word = frontier.popleft()
        if state == (a, b):
            return word
        if len(word) == 3:
            continue
        for i, src in enumerate(state):
            for d in range(1, n // 2 + 1):
                dest = (src + d) % n
                if dest == state[1 - i]:
                    continue
                new = (dest, state[1]) if i == 0 else (state[0], dest)
                if new not in seen:
                    frontier.append((new, word + ((src, dest),)))
                    seen.add(new)
    return None


@lru_cache(maxsize=3)
def local_route(index):
    return PUZZLES[index].search()["moves"]


def circle_word(table, plans=None):
    """Concrete expansion of the upper-bound proof. Optimality is not promised."""
    n = len(table)
    if (not 5 <= n <= 63 or n % 2 == 0 or
            any(type(x) is not int or not 0 <= x < n for x in table) or len(set(table)) != 2):
        raise ValueError("Use a zero-based rank-two map of odd order 5..63")
    table, m = list(table), n // 2
    a, b = sorted(set(table))
    A, B = (roots(n, tuple(i for i, j in enumerate(table) if j == t)) for t in (a, b))

    def direct(candidates, dest):
        return next((i for i in candidates if i == dest or edge(n, i, dest)), None)

    u, v = direct(A, a), direct(B, b)
    plan = "direct"
    aliases = []
    if u is not None or v is not None:
        x = A[0] if u is None else u
        y = B[0] if v is None else v
        path = pair_path(n, x, y, a, b)
        if path is None:
            raise ArithmeticError("The direct schedule failed")
        suffix = list(path)
    else:
        x = max(A, key=lambda i: (i - a) % n)
        y = max(B, key=lambda i: (i - b) % n)
        if not edge(n, x, y):
            x, y, a, b = y, x, b, a
        if not ((y - x) % n == m and (a - x) % n > m and (b - x) % n < m):
            raise ArithmeticError("Incorrect terminal geometry")
        last = (x - 1) % n
        if b == x:
            w = last if last != a else (y + 1) % n
            index, aliases = 0, [x, y, w, a]
        elif a == last:
            index, aliases = 1, [x, y, a, b]
        else:
            index, aliases = 2, [x, y, last, a, b]
        puzzle = PUZZLES[index]
        plan = puzzle.name
        if plans is None:
            moves = local_route(index)
        else:
            hit = puzzle.assess(plans[plan])
            if not hit["valid"]:
                raise ValueError("Invalid reduced plan")
            moves = hit["moves"]
        if [table[i] for i in aliases] != [aliases[i] for i in puzzle.targets]:
            raise ArithmeticError("Wrong embedding of the puzzle")
        suffix = [(aliases[i], aliases[j]) for i, j in moves]
    final = action(n, suffix)
    seeds = [i for i in range(n) if final[i] == table[i]]
    if not {x, y}.issubset(seeds) or len(suffix) > 1 + len(seeds):
        raise ArithmeticError("Inadequate seed credit")
    # Grow a forest backwards from the successes, then reverse its edges in time.
    covered = set(seeds)
    prefix = []
    todo = deque(seeds)
    while todo:
        dest = todo.popleft()
        for src in range(n):
            if src not in covered and table[src] == table[dest] and edge(n, src, dest):
                prefix.append((src, dest))
                covered.add(src)
                todo.append(src)
    prefix.reverse()
    word = prefix + suffix
    if len(covered) != n or len(word) > n + 1 or action(n, word) != table:
        raise ArithmeticError("Rank-two expansion failed")
    return {"table": table, "roots": [x, y], "case": plan, "embedding": aliases,
            "seeds": seeds, "prefix": [list(e) for e in prefix], "suffix": [list(e) for e in suffix],
            "word": [list(e) for e in word], "length": len(word), "bound": n + 1}
