"""Executable semantics. All states, letters and encodings are zero-based."""
from collections import Counter
from dataclasses import dataclass


@dataclass(frozen=True, order=True)
class Task:
    n: int
    r: int
    a: int
    q: int

    def __post_init__(self):
        if not (all(type(v) is int for v in self.key) and self.a > 0
                and self.q > 0 and self.a * self.q <= self.r < self.n):
            raise ValueError("Require positive a, q and a*q <= r < n")

    @property
    def key(self):
        return self.n, self.r, self.a, self.q


def tasks(n):
    for r in range(1, n):
        for a in range(1, r + 1):
            for q in range(1, r // a + 1):
                yield Task(n, r, a, q)


def expand(t, c, h):
    n, r, _, _ = t.key
    if type(c) is not int or type(h) is not int or not (0 <= c < r and 1 <= h <= r):
        raise ValueError("Cut out of range")
    tail = list(range(r, n))
    return list(reversed(range(h))) + tail + (list(reversed(range(r))) + tail) * c


def canonical(t):
    c, u = divmod(t.r - 1, t.q)
    return c, u * (c + 1) + t.a


def signature(image):
    """Peel tails by walking the functional graph and record every cycle length."""
    visited, lengths = set(), Counter()
    for x in range(len(image)):
        path = {}
        while x not in visited:
            path[x] = len(path)
            visited.add(x)
            x = image[x]
        if x in path:
            lengths[len(path) - path[x]] += 1
    if len(lengths) != 1:
        raise ValueError("Expected one common period")
    q, a = next(iter(lengths.items()))
    return len(set(image)), a, q


def evaluate(n, word):
    if any(type(i) is not int or not 0 <= i < n for i in word) or len(set(word)) != n:
        raise ValueError("Not a full word")
    image = []
    for x in range(n):
        for i in word:
            if x == i:
                x = (x + 1) % n
        image.append(x)
    return tuple(image)


def verify(t, word):
    """Recheck by direct iteration, independently of the cycle decomposition."""
    image = evaluate(t.n, word)
    if len(set(image)) != t.r:
        raise ValueError("Wrong rank")
    row = list(range(t.n))
    for k in range(1, t.n + 1):
        row = [image[x] for x in row]
        observed = sum(i == x for i, x in enumerate(row))
        expected = t.a * t.q if k % t.q == 0 else 0
        if observed != expected:
            raise ValueError(f"At iterate {k}, expected {expected}, found {observed}")
    return image


def square_cost(r, q):
    c, e = divmod(r, q)
    return (q - e) * c**2 + e * (c + 1)**2


def optimum(t):
    return t.a * (t.n - t.r) + square_cost(t.r, t.q)


def spectrum(n, r, m):
    """Closed counts, one quota per possible cycle length. No word search."""
    if not (0 < r < n and m >= 0):
        raise ValueError("Require 0 < r < n and a nonnegative budget")
    quotas = [min(r // q, max(0, m - square_cost(r, q)) // (n - r))
              for q in range(1, r + 1)]
    return {"n": n, "r": r, "length": m, "count": sum(quotas),
            "quotas_by_period_from_1": quotas, "universal_length": n * r}


def balanced(t):
    """Route one representative per fiber. The fixed order breaks ties only."""
    n, r, a, q = t.key
    c, e = divmod(r, q)
    m, short = n - r, (q - e) * c
    z = [i if i < a else i + m for i in range(r)]
    target = [i + m + c + (i >= short) for i in range(r)]
    word = []
    while z != target:
        for i in range(r):
            ahead = z[i + 1] if i + 1 < r else z[0] + n
            if z[i] < target[i] and z[i] + 1 < ahead:
                word.append(z[i] % n)
                z[i] += 1
                break
        else:
            raise RuntimeError("No movable representative")
    return word
