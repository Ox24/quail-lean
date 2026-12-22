"""Small quotient searches for the rank-two tournament theorem."""
from collections import deque
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import subprocess

from . import codex
from .runtime import digest, pack


@dataclass(frozen=True)
class Puzzle:
    name: str
    targets: tuple
    arcs: tuple

    def prompt(self):
        return ("Find a sequence of arc indices. Start with the identity array "
                f"{list(range(len(self.targets)))}. Arcs in zero-based order are "
                f"{pack([list(e) for e in self.arcs])}. Applying arc [i,j] replaces "
                "every current occurrence of i with j. Apply left to right. "
                f"The desired array is {list(self.targets)}. Positions 0 and 1 MUST "
                "match. Other positions are optional. The number of moves must be at "
                "most one plus the TOTAL number of positions matching the desired array "
                "at the end. Return JSON with the single key word, an array of zero-based "
                "arc indices. Use no tools or files.")

    def successes(self, state):
        return [i for i, t in enumerate(self.targets) if state[i] == t]

    def assess(self, word):
        if (type(word) is not list or len(word) > len(self.targets) + 1 or
                not all(type(k) is int and 0 <= k < len(self.arcs) for k in word)):
            return {"valid": False, "reason": "malformed or over budget"}
        state = list(range(len(self.targets)))
        for k in word:
            i, j = self.arcs[k]
            state = [j if t == i else t for t in state]
        hit = self.successes(state)
        return {"valid": hit[:2] == [0, 1] and len(word) <= 1 + len(hit),
                "moves": [list(self.arcs[i]) for i in word],
                "final": state, "covered": hit, "excess": len(word) - len(hit)}

    def search(self, credit=True):
        """BFS on transformations. Uniform edge cost makes the first visit cheapest."""
        start = tuple(range(len(self.targets)))
        seen = {start}
        queue = deque([(start, [])])
        while queue:
            state, word = queue.popleft()
            hit = self.successes(state)
            budget = 1 + len(hit) if credit else 3
            if hit[:2] == [0, 1] and len(word) <= budget:
                return {"word": word, "states": len(seen), **self.assess(word)}
            if len(word) == (1 + len(start) if credit else 3):
                continue
            for k, (i, j) in enumerate(self.arcs):
                image = tuple(j if t == i else t for t in state)
                if image not in seen:
                    queue.append((image, word + [k]))
                    seen.add(image)
        return {"word": None, "states": len(seen)}


PUZZLES = (
    Puzzle("return", (3, 0, 3, 3), ((0, 1), (1, 2), (1, 3), (2, 0), (3, 0))),
    Puzzle("coincide", (2, 3, 2, 3), ((0, 1), (0, 3), (3, 1), (1, 2), (2, 0), (2, 3))),
    Puzzle("separate", (3, 4, 3, 3, 4),
           ((0, 1), (0, 4), (4, 1), (1, 2), (1, 3), (2, 0), (2, 4), (3, 0), (3, 2))),
)


def propose(puzzle):
    try:
        word, model = codex.request(puzzle.prompt(), "word", codex.WORD)
        return {"word": word, "model": model}
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
        return {"error": type(error).__name__}


def proposals(jobs=3):
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        return dict(zip((p.name for p in PUZZLES), pool.map(propose, PUZZLES), strict=True))


def trial(replies=None, jobs=3):
    if replies is not None and set(replies) != {p.name for p in PUZZLES}:
        raise ValueError("Expected one reply per puzzle")

    def solve(p):
        local = p.search()
        row = {"prompt": p.prompt(), "prompt_sha256": digest(p.prompt()),
               "local": local, "fixed_budget": p.search(credit=False), "selected": "local"}
        if replies is not None:
            reply = replies[p.name]
            row["proposer"] = {**reply, **p.assess(reply.get("word"))}
            if row["proposer"]["valid"]:
                row["selected"] = "proposer"
        return row

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        return dict(zip((p.name for p in PUZZLES), pool.map(solve, PUZZLES), strict=True))


def certificate(rows):
    words = []
    for puzzle in PUZZLES:
        row = rows[puzzle.name]
        hit = puzzle.assess(row[row["selected"]]["word"])
        if not hit["valid"]:
            raise ValueError("No valid suffix for " + puzzle.name)
        words.append("[" + ", ".join(f"({a}, {b})" for a, b in hit["moves"]) + "]")
    return "Tournament.of_routes " + "\n    ".join(words) + " (by decide) (by decide) (by decide)"
