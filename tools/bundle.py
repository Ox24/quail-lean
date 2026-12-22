"""Build the portable Python CLI from the same sources as the repository."""
import argparse
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
MAIN = '''"""Run the bundled trusted source tree in temporary storage."""
from pathlib import Path
import runpy
import sys
import tempfile
from zipfile import ZipFile

with tempfile.TemporaryDirectory(prefix="witness-census-") as directory:
    with ZipFile(sys.argv[0]) as package:
        for record in package.infolist():
            if record.filename != "__main__.py":
                package.extract(record, directory)
    sys.path.insert(0, directory)
    runpy.run_module("census", run_name="__main__")
'''


def bundle(target):
    paths = [ROOT / "lean-toolchain"]
    for pattern in ("census/*.py", "lean/**/*.lean", "data/*.json", "data/*-prompt.txt",
                    "examples/goals/*.lean"):
        paths.extend(ROOT.glob(pattern))
    target.parent.mkdir(exist_ok=True, parents=True)
    with ZipFile(target, "w") as archive:
        def add(name, blob):
            entry = ZipInfo(name, (2026, 12, 22, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, blob, compress_type=ZIP_DEFLATED, compresslevel=9)
        add("__main__.py", MAIN)
        for file in sorted(paths, key=lambda p: p.as_posix()):
            add(file.relative_to(ROOT).as_posix(), file.read_bytes().replace(b"\r\n", b"\n"))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--out", type=Path, default=ROOT / "dist/witness-census.pyz")
    args = cli.parse_args()
    bundle(args.out)
    print("Built", args.out)
