import json
from unittest import TestCase
from unittest.mock import patch

from census.lean import pilot_sync, read
from census.probes import decode, plan, select, exhaustive
from census.domain import spectrum
from census.runtime import ROOT, Swarm
from census.swarm import analyze, collect, make_prompt
from examples.chains import example
from tools.check_probes import check_catalogue
from tools.verify_evidence import archived


class Archive(TestCase):
    def test_pilot_shape(self):
        for corruption in ("extra", "type"):
            def altered(path):
                if path.name != "proposals.json":
                    return read(path)
                obj = json.loads(read(path))
                if corruption == "extra":
                    obj["D"] = []
                else:
                    self.assertEqual(obj["A"][1][0], 1)
                    obj["A"][1][0] = True
                return json.dumps(obj)
            with patch("census.lean.read", side_effect=altered), self.assertRaises(ValueError):
                pilot_sync()

    def test_probe_archive(self):
        schedule = plan(17, 12, 60)
        archive = json.loads(read(ROOT / "data/large.json"))
        check_catalogue(archive, schedule)
        archive["rows"][0] = archive["rows"][1]
        with self.assertRaises(ValueError):
            check_catalogue(archive, schedule)

    def test_submission_links(self):
        for corruption in ("missing", "overwritten", "bool", "invalid"):
            def altered(path):
                if path.name != "live.json":
                    return read(path)
                obj = json.loads(read(path))
                props = obj["proposals"]
                if corruption == "missing":
                    props["extra"] = dict(props["balanced"])
                    del props["extra"]["submission"]
                elif corruption == "overwritten":
                    props["balanced"]["submission"] = 0
                    props["extra"] = dict(props["balanced"], submission=1)
                elif corruption == "bool":
                    props["balanced"]["submission"] = True
                else:
                    props["rotation"]["submission"] = 0
                return json.dumps(obj)
            with patch("tools.verify_evidence.read", side_effect=altered), self.assertRaises(ValueError):
                archived()


class Probing(TestCase):
    def test_minimum(self):
        for r in range(1, 10):
            n = r+3
            for m in range(0, n*r+1, 4):
                caps = spectrum(n, r, m)["quotas_by_period_from_1"]
                self.assertEqual(len(select(caps)), len(exhaustive(caps)))
        self.assertEqual(plan(4, 3, 12)["queries"], 2)
        self.assertEqual(plan(17, 12, 21)["queries"], 2)

    def test_decode(self):
        p = plan(17, 12, 60)
        self.assertEqual(p["probes"], [5, 6, 7, 8, 9, 10, 12])
        self.assertEqual(decode(p, [0, 6, 0, 0, 6, 0, 6]), (2, 3))
        self.assertEqual(decode(p, [0]*7), (1, 11))
        with self.assertRaises(ValueError):
            decode(p, [0, 0, 0, 0, 6, 0, 6])
        with self.assertRaises(ValueError):
            decode(p, [False]*7)


class Coordination(TestCase):
    def test_module(self):
        self.assertEqual(example(), {(4, 2)})
        with self.assertRaises(ValueError):
            Swarm(3, module="-c")

    def test_swarms(self):
        for key, task, counts in [("swarm", (7, 5, 15), (15, 15, 14, 4, 4, 0)),
                                  ("stress", (17, 12, 60), (15, 15, 11, 9, 5, 6))]:
            self.assertEqual(make_prompt(*task), read(ROOT / f"data/{key}-prompt.txt").strip())
            replies = json.loads(read(ROOT / f"data/{key}.replies.json"))
            result, text = analyze(*task, replies)
            c = result["model_counts"]
            self.assertEqual((c["valid"], c["words"], c["maps"], c["profiles"], c["shared"],
                              len(result["missing_before_repair"])), counts)
            self.assertEqual(text, read(ROOT / f"data/{key}.lean"))
            with self.assertRaises(ValueError):
                analyze(*task, [replies[0], replies[0]])

    def test_malformed_and_failure(self):
        with patch("census.codex.request", side_effect=RuntimeError("local detail")):
            replies = collect("example", 2)
        self.assertEqual([x["source"] for x in replies], ["A", "B"])
        self.assertTrue(all(x["failure"] == "RuntimeError" for x in replies))
        replies.append({"source": "C", "words": [[0]*15, [1], [True]*15]})
        result, _ = analyze(7, 5, 15, replies)
        self.assertEqual(result["model_counts"]["valid"], 0)
        self.assertEqual(result["final_sources"], ["repair"]*4)
