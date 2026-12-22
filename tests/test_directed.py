import unittest

from census.directed import certificate, search
from census.goals import compile_candidate, propose
from tools.check_continuations import forward, small, verify


CIRCLE = [(i, (i+j) % 5) for i in range(5) for j in (1, 2)]
HARD = [4, 1, 1, 4, 4]


class Directed(unittest.TestCase):
    def test_exact(self):
        row, proof = certificate(CIRCLE, HARD)
        self.assertEqual((row["length"], row["count"]), (6, 23))
        self.assertEqual((row["states"], row["proof_nodes"]), (172, 285))
        self.assertEqual(proof[0], "proved")
        self.assertNotIn("native_decide", proof[2])
        self.assertEqual(search([], [0])["count"], 1)
        self.assertEqual(search([], [1, 0])["status"], "unreachable")
        self.assertEqual(search([(0, 0)], [0])["length"], 0)

    def test_limits(self):
        x, nope = certificate(CIRCLE, HARD, limit=1)
        self.assertIsNone(nope)
        self.assertEqual(x["status"], "unknown")
        x, nope = certificate(CIRCLE, HARD, nodes=1)
        self.assertIsNone(nope)
        self.assertEqual(x["status"], "found")
        self.assertIn("proof_limit", x)
        for edges in ([(1, 0), (1, 0)], [(False, 1)], [(1,)], [(1, 2)]):
            with self.assertRaises(ValueError):
                search(edges, [0, 1])

    def test_fixed_graphs(self):
        data = small()
        self.assertEqual(data["comparisons"], 1728)
        self.assertEqual((data["strict"]["minimal"], data["strict"]["projected"]), (2, 3))
        row = verify(4, [(i, (i+1) % 4) for i in range(4)], "cycle")
        self.assertEqual(row["ranks"]["2"]["classes"], [25, 38])
        self.assertEqual(row["ranks"]["2"]["horizon"], 10)

    def test_repeated_distinct_arcs(self):
        # Distinct labeled transitions may arrive at the same projected vector.
        arcs = [(0, 1), (1, 2), (0, 3), (3, 2)]
        row = search(arcs, [2, 2, 2, 2])
        self.assertEqual((row["length"], row["count"]), (3, 6))
        self.assertEqual(row["count"], forward(4, arcs)[1][bytes([2]*4)])

    def test_goals(self):
        def read(edges, table="[0, 0]"):
            return propose(f"∃ w k, Directed.Optimum {edges} {table} w k")
        self.assertIn("receipt", read("[(1,0)]").proposals[0].term)
        self.assertIn("exclude", read("[(0,1)]").proposals[0].term)
        self.assertIn("receipt", read("[]", "[0]").proposals[0].term)
        for text in ("[(1,0),]", "[(1,0),(1,0)]", "[(2,0)]", "[sorry]", "[(1,0)] #eval 1"):
            with self.assertRaises(ValueError):
                read(text)
        task = propose("Tournament.Continuation.SharpHorizon")
        source = compile_candidate(task, task.proposals[0])
        self.assertIn("of_routes", source)
        self.assertNotIn("import Census.RankTwo", source)
        self.assertNotIn("rank_two_minimum", source)

    def test_goal_tampering(self):
        for goal in ("∃ w k, Directed.Optimum [(1,0)] [0,0] w k := by sorry",
                     "∃ w k, Directed.Optimum [(1,0)] [99,0] w k",
                     "Tournament.Continuation.SharpHorizon := by sorry"):
            with self.assertRaises(ValueError):
                propose(goal)


if __name__ == "__main__":
    unittest.main()
