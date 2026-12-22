"""Build from source in a fresh directory, then check data-only submissions."""
import ast
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from .domain import optimum
from .runtime import ROOT, pack

ALLOW = {"propext", "Classical.choice", "Quot.sound"}
ORDER = ("Basic Orbits Uniform Lower Word Spectrum Cut Realization Questions Guard "
         "Cell Joint Deadline Representatives Balanced Windows Anchors Route Sharp Gap Receipt Quota Catalogue "
         "Probes ProbeQuota ProbeChoice ProbePairs ProbeLower ProbePlan ProbeWords "
         "Lift Charge Inflate MapCost MapBlocks MapRoute MapSpectrum MapMaximum MapConstant MapReject "
         "TourCore TourLower TourCircle TourEasy TourTransfer TourCases RankTwo TourCount Residues TourReceipt Continuation Directed").split()


def read(path):
    return path.read_text(encoding="utf-8").replace("\r\n", "\n")


def parse_audit(source, output):
    expected = re.findall(r"^#print axioms ([.\w]+)$", source, re.M)
    found = {}
    for key, axioms in re.findall(r"'([.\w]+)' depends on axioms: \[([^\]]*)\]", output):
        used = set(axioms.split(", ")) if axioms else set()
        if used - ALLOW:
            raise ValueError(f"{key} uses unexpected axioms {used - ALLOW}")
        found[key] = sorted(used)
    for key in re.findall(r"'([.\w]+)' does not depend on any axioms", output):
        found[key] = []
    if not expected or len(expected) != len(set(expected)) or set(expected) != found.keys():
        raise ValueError("Incomplete Lean trust report: " + output[-500:])
    return found


def pilot_sync():
    text = read(ROOT / "lean/Census/Deadline.lean")
    literal = text.split("def proposals", 1)[1].split(":=", 1)[1].split("abbrev Proposal", 1)[0]
    saved = json.loads(read(ROOT / "data/proposals.json"))
    expected = dict(zip("ABC", ast.literal_eval(literal.strip()), strict=True))
    if pack(expected) != pack(saved):
        raise ValueError("Lean and JSON deadline proposals differ")


def declaration(t, word, number=0):
    # No proof text, theorem names or expressions from a proposer enter Lean.
    if not (all(type(x) is int and 0 <= x < t.n for x in word)
            and type(number) is int and number >= 0):
        raise ValueError("Expected a bounded list of natural numbers")
    args = " ".join(map(str, t.key))
    target, proof = "Optimal", "verify_optimal (by decide) (by decide)"
    if len(word) != optimum(t):
        target = "Valid"
        proof = f"(verify_word (by decide : feasible {args} {word} = true)).1"
    return (f"theorem submission{number} : {target} {args} {word} :=\n  {proof}\n"
            f"#print axioms submission{number}\n")


def receipt(rows):
    return ("import Census.Receipt\nopen Census\nset_option maxHeartbeats 8000000\n"
            "set_option maxRecDepth 8192\n\n" +
            "\n".join(declaration(t, w, i) for i, (t, w) in enumerate(rows)))


def check(executable="lean", extra=None, *, batches=None):
    """No .olean reuse or network. The compiler and source tree are trusted."""
    pilot_sync()
    path = shutil.which(executable)
    if path is None:
        raise FileNotFoundError("Lean 4.19.0 is required. Set --lean to its executable.")
    path = str(Path(path).absolute())
    with tempfile.TemporaryDirectory(prefix="census-") as directory:
        root = Path(directory)
        env = dict(os.environ, LEAN_PATH=str(root))
        shutil.copyfile(ROOT / "lean-toolchain", root / "lean-toolchain")
        def lean(*args):
            p = subprocess.run([path, *args], cwd=root, env=env, encoding="utf-8",
                               capture_output=True, timeout=600)
            if p.returncode or "warning:" in p.stdout or "warning:" in p.stderr:
                raise RuntimeError(f"Lean {args} failed:\n{p.stdout[-2400:]}\n{p.stderr[-500:]}")
            return p.stdout

        version = lean("--version").strip()
        if "version 4.19.0," not in version:
            raise ValueError(f"Expected Lean 4.19.0, got {version}")
        names = ["Census/" + k for k in ORDER] + ["Census"]
        hashes = {}
        for module in [*names, "Audit"]:
            file = module + ".lean"
            source = read(ROOT / "lean" / file)
            target = root / file
            target.parent.mkdir(exist_ok=True)
            target.write_bytes(source.encode())
            hashes[file] = sha256(target.read_bytes()).hexdigest()
            if module != "Audit":
                lean("-o", module + ".olean", file)
        report = {"compiler": version, "sources": hashes, "axioms": parse_audit(
            read(root / "Audit.lean"), lean("Audit.lean"))}
        def verify(source):
            (root / "Submitted.lean").write_bytes(source.encode())
            result = parse_audit(source, lean("-s131072", "-j2", "Submitted.lean"))
            return {"submissions": result, "submitted_sha256": sha256(source.encode()).hexdigest()}

        if extra is not None:
            report.update(verify(extra))
        if batches is not None:
            report["batches"] = {}
            for name, source in batches.items():
                print("Checking", name, flush=True)
                report["batches"][name] = verify(source)
        return report
