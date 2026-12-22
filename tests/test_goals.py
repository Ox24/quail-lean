import itertools
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from census import arith
from census.count_routes import counted
from census.goals import check_search, compile_candidate, propose, read_goal
from census.kernel import closure
from census.maps import prescribe, solve_map, trace
from census.routing import PUZZLES, certificate, trial
from census.runtime import ROOT
from census.tournament import action, circle_word
from tools.check_maps import audit
from tools.check_tournaments import census, targets


class FixedMap(unittest.TestCase):
    def test_constant_and_single_lap(self):
        for n in range(2, 9):
            for site in range(n):
                base = solve_map([site] * n)
                self.assertEqual(base["length"], n-1)
                self.assertEqual(base["counts"][site], 0)
                self.assertEqual(solve_map([site]*n, True)["length"], n)
        self.assertEqual(solve_map([1,1,2,3], True)["counts"], [4,3,3,3])
        self.assertEqual(solve_map([1,1,2,3])["counts"], [1,0,0,0])

    def test_order_and_obstructions(self):
        self.assertEqual(solve_map([2,1,2])["word"], [2,1,0,2,1,0])
        self.assertEqual(solve_map([0,0,1])["length"], 5)
        self.assertEqual(solve_map([0,2,1,1])["obstruction"]["indices"], [1,3])
        self.assertIn("obstruction", solve_map([0,1,2]))
        for invalid in ([0], [1,2], [-1,0], [0,False], ["0",1]):
            with self.assertRaises(ValueError):
                solve_map(invalid)

    def test_shortest_paths(self):
        for n in range(2, 6):
            row = audit(n)
            self.assertEqual(row["tables_classified"], n**n)

    def test_vectors(self):
        for table in ([1,1,2,3], [2,1,2], [1,1,1], [1,0,0]):
            n = len(table)
            states = {(tuple(range(n)), (0,)*n)}
            for _ in range(7):
                new = set()
                for image, counts in states:
                    for i in range(n):
                        final = tuple((x+1)%n if x == i else x for x in image)
                        want = list(counts)
                        want[i] += 1
                        new.add((final, tuple(want)))
                states = new
            for counts in itertools.product(range(8), repeat=n):
                if sum(counts) != 7:
                    continue
                answer = prescribe(table, counts)
                self.assertEqual(answer["possible"], (tuple(table), counts) in states)
                if answer["possible"]:
                    self.assertEqual(trace(n, answer["word"])[0], table)
        self.assertFalse(prescribe([1,1,2,3], [2,1,0,0])["possible"])
        self.assertTrue(prescribe([1,1,2,3], [4,4,3,3])["possible"])
        with self.assertRaises(ValueError):
            prescribe([1,1], [1,-1])


class Tournament(unittest.TestCase):
    def setUp(self):
        self.replies = json.loads((ROOT / "data/routing.replies.json").read_text())

    def test_surfaces(self):
        local = trial()
        worker = trial(self.replies)
        self.assertNotEqual(certificate(worker), certificate(local))
        self.assertEqual([len(r["proposer"]["moves"]) for r in worker.values()], [4,4,5])
        self.assertTrue(all(r["selected"] == "proposer" for r in worker.values()))
        self.assertTrue(all(r["fixed_budget"]["word"] is None for r in worker.values()))
        self.assertTrue(all(len(r["local"]["moves"]) == 4 for r in worker.values()))
        self.assertEqual(closure(["Census.TourCases"]).get("Census.RankTwo"), None)

    def test_malformed_and_repair(self):
        self.replies["return"]["word"] = [True, -1]
        bad = trial(self.replies)
        self.assertEqual(bad["return"]["selected"], "local")
        self.assertFalse(bad["return"]["proposer"]["valid"])
        self.assertNotIn("True", certificate(bad))
        with self.assertRaises(ValueError):
            trial({"return": {}})

    def test_expansion(self):
        plans = {k: v["word"] for k, v in self.replies.items()}
        for n in (5, 7):
            difficult = 0
            for t in targets(n):
                r = circle_word(t, plans)
                self.assertLessEqual(r["length"], n+1)
                self.assertEqual(action(n, r["word"]), list(t))
                difficult += r["case"] != "direct"
            self.assertEqual(difficult, n * (n//2)**2)
        with self.assertRaises(ValueError):
            circle_word([1,1,2,2])
        with self.assertRaises(ValueError):
            circle_word([1,1,1,1,1])
        with self.assertRaises(ValueError):
            circle_word([4,1,1,4,4], {"coincide": []})

    def test_count_reverse_and_forward(self):
        rows, _, _ = counted(True)
        self.assertEqual([r["words"] for r in rows], [4,4,138])
        self.assertEqual(sum(r["lemmas"] for r in rows), 541)
        for p, r in zip(PUZZLES, rows, strict=True):
            result = census(p)
            self.assertEqual(result["words"], r["words"])
            self.assertEqual(result["actions"], len(r["effects"]))
            self.assertEqual(result["fixed_budget"], 0)


class GoalInterface(unittest.TestCase):
    def test_file(self):
        path = ROOT / "examples/goals/RankTwo.lean"
        goal = read_goal(path)
        case = propose(goal)
        self.assertEqual(case.kind, "rank-two")
        src = compile_candidate(case, case.proposals[0])
        self.assertIn("Tournament.of_routes", src)
        self.assertNotIn("rank_two_minimum", src)
        self.assertNotIn("import Census.RankTwo", src)
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp)/"bad.lean"
            bad.write_text("import Std\n#eval 1\ndef Target : Prop := 1=1\n")
            with self.assertRaises(ValueError):
                read_goal(bad)

    def test_closed_language(self):
        for term in ("1=1 := by trivial", "a = 1", "1=1 #eval 0", "1=1\naxiom foo : False",
                     "∀ sorry : Nat, sorry=1", "∀ x : Nat, x ^ x = 1",
                     "∀ x : Nat, (x^12)^12 = x", "∀ n : Nat, n = 1 -- anything",
                     "∃ w, MapCost.Best [0,1] false w\nend", "0 + 1", "import Std"):
            with self.subTest(term=term), self.assertRaises(ValueError):
                propose(term)
        with self.assertRaises(ValueError):
            closure(["Census.Other"])

    def test_nat(self):
        self.assertEqual(propose("0 - 1 = 0").proposals[0].status, "proved")
        self.assertEqual(propose("1 / 0 = 0 ∧ 4 % 0 = 4").proposals[0].status, "proved")
        f = arith.Parser("∀ n : Nat, n * n = n").parse()
        found, evidence = arith.finite(f, 5, 6)
        self.assertEqual(found[0], "refuted")
        self.assertEqual(evidence["values"], [2])
        g = arith.Parser("∃ x : Nat, x * x = 2401").parse()
        self.assertIsNone(arith.finite(g, 32, 500)[0])
        self.assertEqual(arith.finite(g, 49, 500)[1]["values"], [49])
        self.assertEqual(arith.finite(g, 49, 5)[1]["checked"], 5)
        self.assertEqual(propose("forall n : Nat, n^3%3=n%3").proposals[0].agent, "residues")

    def test_unknown_and_rejected(self):
        class Checker:
            version, root = "test", Path("test")
            def build(self, modules):
                return {}
            def check(self, source, index):
                raise RuntimeError("invalid proof")
        s = propose("∃ x : Nat, x*x=2401")
        result, proof = check_search(Checker(), s, attempts=1)
        self.assertEqual(result["status"], "unknown")
        self.assertIsNone(proof)
        self.assertEqual(len(result["attempts"]), 1)

    def test_untrusted_proposals(self):
        with patch("census.codex.request", return_value=(["admit"], "local stub")) as request:
            s = propose("1=1", ask=True)
        self.assertEqual(request.call_count, 3)
        self.assertEqual(s.proposals[0].agent, "enumeration")
        self.assertNotIn("admit", compile_candidate(s, s.proposals[0]))

    def test_models_off_by_default(self):
        with patch("census.codex.request", side_effect=AssertionError):
            propose("Tournament.RankTwoMinimum")
            propose("∃ x : Nat, x+1=5")
            self.assertEqual(propose("UniversalLength 17 12 203").proposals[0].status, "refuted")
            self.assertEqual(propose("UniversalLength 17 12 204").proposals[0].status, "proved")
