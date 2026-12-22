"""Public names, reproducible downloads and backwards compatibility."""
import json
import re
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
import xml.etree.ElementTree as ET

from census import __version__
from census.runtime import ROOT
from tools.bundle import bundle
from tools.explorer import page


def invoke(*args, cwd=ROOT, status=0):
    r = subprocess.run([sys.executable, *args], cwd=cwd, text=True, capture_output=True,
                       encoding="utf-8", timeout=60)
    if r.returncode != status:
        raise AssertionError((r.returncode, r.stdout, r.stderr))
    return r


class EntryPoints(unittest.TestCase):
    def test_quail_and_census(self):
        for command in ("quail", "census"):
            self.assertEqual(invoke("-m", command, "--version").stdout.strip(), __version__)
            help_text = invoke("-m", command, "--help").stdout
            self.assertIn("Quantifying Unique Answers in Lean", help_text)
            self.assertIn(f"python -m {command} graph 4 1 1 4 4 --circle", help_text)
            self.assertIn("unrecognized arguments",
                          invoke("-m", command, "audit", "--bogus", status=2).stderr)

    def test_portable_and_local_match(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            portable, legacy = root / "quail.pyz", root / "witness-census.pyz"
            bundle(portable)
            bundle(legacy)
            self.assertEqual(portable.read_bytes(), legacy.read_bytes())
            cmd = ["graph", "4", "1", "1", "4", "4", "--circle"]
            output = root / "report.json"
            expected = None
            for prefix, cwd in ((["-m", "quail"], ROOT), (["-m", "census"], ROOT),
                                ([portable], root), ([legacy], root)):
                invoke(*prefix, *cmd, "--out", output, cwd=cwd)
                content = output.read_bytes()
                if expected is None:
                    expected = content
                self.assertEqual(expected, content)
                evidence = json.loads(content)["evidence"]
                self.assertEqual((evidence["length"], evidence["count"]), (6, 23))
                output.unlink()
            self.assertIn("python quail.pyz", invoke(portable, "--help", cwd=root).stdout)
            self.assertIn("RankTwo", invoke(portable, "prove", "--help", cwd=root).stdout)

    def test_standalone_explorer(self):
        html = (ROOT / "explorer.html").read_text(encoding="utf-8")
        self.assertIn(f"/download/v{__version__}/quail.pyz", html)
        self.assertIn("Quantifying Unique Answers in Lean", html)
        self.assertIn("data:image/svg+xml", html)
        self.assertNotIn("<script src=", html)
        self.assertEqual(page(), html)


class Diagrams(unittest.TestCase):
    def test_trial_grouping(self):
        svg = ET.parse(ROOT / "brand/census.svg")
        data = json.loads((ROOT / "data/stress.json").read_text(encoding="utf-8"))
        images, words, profiles = [], {}, {}
        for row in data["assessments"]:
            if row["image"] not in images:
                images.append(row["image"])
            index = str(images.index(row["image"]))
            words[row["source"] + str(row["index"])] = index
            profiles[index] = " × ".join(map(str, row["code"]))
        word_edges = [(p.get("data-word"), p.get("data-map")) for p in svg.iter() if p.get("data-word")]
        profile_edges = [(p.get("data-image"), p.get("data-profile")) for p in svg.iter() if p.get("data-image")]
        self.assertCountEqual(word_edges, words.items())
        self.assertCountEqual(profile_edges, profiles.items())
        # Follow the drawn lines as well as their labels. The end of one
        # edge must coincide with the start of the corresponding next edge.
        def ends(p):
            x0, y0, _, _, _, _, x1, y1 = map(float, re.findall(r"\d+(?:\.\d+)?", p.get("d")))
            return (x0, y0), (x1, y1)

        mapped, codes = {}, {}
        for edge in svg.iter():
            if edge.get("data-image"):
                start, end = ends(edge)
                mapped[edge.get("data-image")] = start
                self.assertEqual(codes.setdefault(end, edge.get("data-profile")), edge.get("data-profile"))
        self.assertEqual(len(set(mapped.values())), len(images))
        self.assertEqual(len(codes), len(set(profiles.values())))
        for edge in svg.iter():
            if edge.get("data-word"):
                self.assertEqual(ends(edge)[1], mapped[edge.get("data-map")])
        self.assertCountEqual([p.get("data-missing") for p in svg.iter() if p.get("data-missing")],
                              [" × ".join(map(str, pair)) for pair in data["missing_before_repair"]])

    def test_route_snapshots(self):
        html = (ROOT / "explorer.html").read_text(encoding="utf-8")
        data, _ = json.JSONDecoder().raw_decode(html.split("const dataset=", 1)[1])
        route = data["routes"]["41144"]["worker"]
        frames = ["01234"]
        moves = []
        for segment in (route["prefix"], route["suffix"]):
            state = frames[-1]
            for start, end in segment:
                state = state.replace(str(start), str(end))
                moves.append(f"{start} → {end}")
            frames.append(state)
        self.assertEqual(frames[-1], "41144")
        svg = ET.parse(ROOT / "brand/route.svg")
        self.assertEqual([p.get("data-frame") for p in svg.iter() if p.get("data-frame")], frames)
        self.assertEqual([p.text for p in svg.iter() if " → " in (p.text or "")], moves)
