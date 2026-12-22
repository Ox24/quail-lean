"""Build the portable Python CLI from the same sources as the repository."""
import argparse
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
MAIN = '''"""Run the bundled trusted source tree in temporary storage."""
from pathlib import Path
import sys
import tempfile
from zipfile import ZipFile

with tempfile.TemporaryDirectory(prefix="quail-lean-") as directory:
    with ZipFile(sys.argv[0]) as package:
        for record in package.infolist():
            if record.filename != "__main__.py":
                package.extract(record, directory)
    sys.path.insert(0, directory)
    from census.__main__ import cli
    cli("python " + Path(sys.argv[0]).name)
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
    cli.add_argument("--out", type=Path, help="Override the default names in dist/")
    args = cli.parse_args()
    target = args.out or ROOT / "dist/quail.pyz"
    bundle(target)
    print("Built", target)
    if args.out is None:
        # Keep the existing download name and build scripts working.
        previous = target.with_name("witness-census.pyz")
        previous.write_bytes(target.read_bytes())
        print("Built", previous)
