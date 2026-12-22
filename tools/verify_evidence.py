"""Bind recorded word lists back to Lean. No hosted model or API calls."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from census.domain import Task, balanced, verify, optimum
from census.lean import check, receipt, read
from census.runtime import write, pack
from census.solve import assess


def archived():
    data = ROOT / "data"
    d = json.loads(read(data / "discovery.json"))
    examples = []
    for key in ("breadth", "constructor"):
        for row in d[key]:
            t = Task(*row["task"])
            w = row["word"]
            verify(t, w)
            examples.append((t, w))
            if key == "breadth":
                examples.append((t, balanced(t)))
    for key in ("worked", "live"):
        run = json.loads(read(data / (key + ".json")))
        t = Task(*run["task"])
        checked = {role: assess(t, row.get("word")) for role, row in run["proposals"].items()}
        words = sorted({tuple(row["word"]) for row in checked.values() if "error" not in row},
                       key=lambda word: (len(word), word))
        for role, row in checked.items():
            if "error" not in row:
                row["submission"] = words.index(tuple(row["word"]))
            if pack(row) != pack(run["proposals"][role]):
                raise ValueError(f"{key} / {role} differs from its stored assessment")
        group = [(t, list(w)) for w in words]
        if receipt(group) != read(data / (key + ".lean")):
            raise ValueError(f"{key} does not match the stored Lean source")
        examples.extend(group)
    return examples


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--out", type=Path, default=ROOT / "runs" / "word-audit.json")
    args = parser.parse_args()
    rows = archived()
    source = receipt(rows)
    report = check(args.lean, source)
    report["cases"] = len(rows)
    report["optimal"] = sum(len(w) == optimum(t) for t, w in rows)
    print("Submissions", len(report["submissions"]), "optimal", report["optimal"])
    write(args.out, report)
    args.out.with_suffix(".lean").write_text(source, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
