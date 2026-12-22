import itertools
import json
import unittest
from unittest.mock import patch

from census.cover import certificate, cover
from census.domain import Task, balanced, canonical, expand, optimum, signature, spectrum, tasks, verify
from census.evidence import cell, pilot, prefixes, support
from census.lean import declaration, parse_audit, pilot_sync
from census.model import catalogue, fit
from census.runtime import ROOT, compare, discover, pack
from census.solve import assess, solve


def partitions(blocks):
    """Enumerate set partitions via insertion. No use of the cell inequalities."""
    if not blocks:
        yield []
        return
    first = blocks[0]
    for tail in partitions(blocks[1:]):
        yield [first] + tail
        for i in range(len(tail)):
            yield tail[:i] + [tail[i] | first] + tail[i + 1:]


class Evidence(unittest.TestCase):
    def test_cells(self):
        for size in range(8):
            for m in range(size + 1):
                for labels in itertools.combinations_with_replacement("ABC", size - m):
                    blocks = [set("ABC")] * m + [{x} for x in labels]
                    actual = {(len(p), sum(len(x) > 1 for x in p)) for p in partitions(blocks)}
                    self.assertEqual(cell(m, labels), actual, (m, labels))

    def test_hole(self):
        records = [("A", 0, "x"), ("B", 1, "x")]
        records += [(agent, i, "y") for i in (2, 3) for agent in "AB"]
        self.assertEqual({b for d, b in support(records) if d == 3}, {1, 3})

    def test_collision(self):
        with self.assertRaises(ValueError):
            support([("A", 0, "x"), ("B", 0, "y")])
        self.assertEqual(support([]), {(0, 0)})

    def test_capacities(self):
        rows = [(i, i, (0, 0, 0)) for i in range(4)]
        self.assertIn((4, 0), support(rows))
        self.assertEqual(prefixes(7, 5, 15, 3, rows), {(1, 1), (2, 1), (2, 2)})
        self.assertEqual(prefixes(7, 5, 15, 3, [(1, 1, (1, 0, 0))]), set())
        self.assertEqual(prefixes(7, 5, 15, 3, [(i, i, (0, 2, 0)) for i in (0, 1)]),
                         {(1, 1)})
        with self.assertRaises(ValueError):
            prefixes(7, 5, 15, 3, [(0, 1, [0, False, 0])])

    def test_pilot(self):
        pilot_sync()
        p = pilot(json.loads((ROOT / "data/proposals.json").read_text()))
        self.assertEqual((p["rows"], p["valid"], p["distinct"], p["shared"]), (24, 24, 20, 3))
        for group in p["policies"].values():
            prior = None
            for row in group:
                pairs = set(row["pairs"])
                self.assertIn((20, 3), pairs)
                if prior is not None:
                    self.assertLessEqual(pairs, prior)
                prior = pairs
        self.assertEqual(p["policies"]["identical"][10]["pairs"], [(20, 3)])
        self.assertEqual(pilot({"X": [[True, [4, 4, 4]]]})["valid"], 0)


class Witnesses(unittest.TestCase):
    def test_quota(self):
        for n in range(2, 11):
            for r in range(1, n):
                group = [t for t in tasks(n) if t.r == r]
                for m in range(n*r+2):
                    count = spectrum(n, r, m)["count"]
                    self.assertEqual(count, sum(optimum(t) <= m for t in group))
                    self.assertEqual(count == len(group), m >= n*r)

    def test_coverage(self):
        result, lean = cover(7, 5, 15)
        self.assertEqual(result["rounds"][0]["missing"], [[1, 2]])
        self.assertEqual(result["rounds"][1]["requested_per_policy"], 1)
        self.assertEqual(len(result["rows"]), 4)
        self.assertIn("Complete 7 5 15", lean)
        result, _ = cover(7, 5, 0)
        self.assertFalse(result["rows"])
        with self.assertRaises(ValueError):
            certificate(4, 2, 6, [(1, 1, ["tactic"])])

    def test_missing_area(self):
        for n in range(2, 13):
            for r in range(1, n):
                group = [t for t in tasks(n) if t.r == r]
                costs = [len(expand(t, *canonical(t))) for t in group]
                area = sum(spectrum(n, r, m)["count"] - sum(l <= m for l in costs)
                           for m in range(n*r))
                total = 0
                for q in range(1, r+1):
                    f, v = r // q, (r+q-1) // q
                    total += f*v - f*(f+1)//2
                self.assertEqual(area, (n-r-1)*total)

    def test_exact_gap(self):
        for n in range(2, 18):
            for t in tasks(n):
                opt = balanced(t)
                self.assertEqual(len(opt), optimum(t))
                self.assertEqual(signature(verify(t, opt)), t.key[1:])
                cut = expand(t, *canonical(t))
                verify(t, cut)
                c, _ = canonical(t)
                self.assertEqual(len(cut) - len(opt), (c + 1 - t.a) * (n - t.r - 1))
                self.assertLessEqual(len(cut), n * t.r)

    def test_shape(self):
        for key in [(3, 3, 1, 2), (3, 1, 1, 2), (3, 2, 0, 1), (4, True, 1, 1)]:
            with self.assertRaises(ValueError):
                Task(*key)
        with self.assertRaises(ValueError):
            signature([0, 2, 1])

    def test_controls(self):
        t = Task(4, 2, 1, 1)
        for word in ([0, 1, 2], [0, 1, 2, 3], [0, 3, 2, 1], [True, 1, 2, 3],
                     ["by sorry"], [-1], [4], None, {}, [0] * 100):
            self.assertIn("error", assess(t, word))
        with self.assertRaises(ValueError):
            declaration(t, ["by sorry"])
        self.assertEqual(assess(t, [0, 1, 3, 0, 2, 3])["excess"], 0)
        self.assertEqual(assess(t, [0, 2, 3, 1, 0, 2, 3])["excess"], 1)

    def test_induction(self):
        self.assertEqual(fit(catalogue(6), 6)["versions"], [(-1, -1, 1, 1, 0)])

    def test_dispatch(self):
        a, b = discover(5, 1), discover(5, 3)
        self.assertEqual(pack(a), pack(b))
        self.assertEqual(a["summary"]["first"]["task"], [4, 2, 1, 1])
        self.assertEqual(compare(a), a["summary"]["compared"])

    def test_repair(self):
        with patch("census.codex.propose", side_effect=[[1], [0, 1, 3, 0, 2, 3]]) as mock:
            r, source = solve(Task(4, 2, 1, 1), ask_codex=True)
            self.assertIn("error", r["proposals"]["codex_1"])
            self.assertEqual(r["proposals"]["codex_2"]["excess"], 0)
            self.assertEqual(mock.call_count, 2)
            self.assertIn("Optimal 4 2 1 1", source)
            self.assertNotIn("Lean checked", r["assurance"])

    def test_audit_controls(self):
        for wrong in ("", "'demo' depends on axioms: [sorryAx]", "'demo' depends on axioms: [rogue]"):
            with self.assertRaises(ValueError):
                parse_audit("#print axioms demo", wrong)

    def test_full_archive(self):
        d = json.loads((ROOT / "data/discovery.json").read_text())
        self.assertEqual(compare(d), 99)
        self.assertEqual(d["summary"]["strict"], 31)


if __name__ == "__main__":
    unittest.main()
