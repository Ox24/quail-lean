"""A fresh, goal-specific Lean build. No project .oleans or hosted tools are used."""
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from .lean import ORDER, parse_audit, read
from .runtime import ROOT


def closure(modules):
    """Select the transitive import closure from the trusted, fixed library."""
    sources = {}
    seen = set()

    def visit(name):
        if name == "Std" or name in sources:
            return
        if not name.startswith("Census.") or name[7:] not in ORDER or name in seen:
            raise ValueError(f"Unknown or cyclic library dependency {name}")
        seen.add(name)
        src = read(ROOT / "lean" / (name.replace(".", "/") + ".lean"))
        for dep in re.findall(r"^import\s+(\S+)", src, flags=re.MULTILINE):
            visit(dep)
        sources[name] = src
    for name in sorted(set(modules)):
        visit(name)
    return sources


class Kernel:
    """Check isolated candidates against one immutable set of library sources."""

    def __init__(self, executable="lean", timeout=120):
        path = shutil.which(executable)
        if path is None:
            raise FileNotFoundError("Install Lean 4.19.0 or set --lean to its executable")
        self.path = str(Path(path).absolute())
        self.timeout = timeout
        self.sources = {}

    def __enter__(self):
        self.temp = tempfile.TemporaryDirectory(prefix="census-goal-")
        self.root = Path(self.temp.name)
        self.env = dict(os.environ, LEAN_PATH=str(self.root))
        try:
            shutil.copyfile(ROOT / "lean-toolchain", self.root / "lean-toolchain")
            self.version = self.invoke("--version").strip()
            if "version 4.19.0," not in self.version:
                raise ValueError("Expected Lean 4.19.0, found " + self.version)
        except BaseException:
            self.temp.cleanup()
            raise
        return self

    def __exit__(self, *exc):
        self.temp.cleanup()

    def invoke(self, *args):
        p = subprocess.run([self.path, *args], cwd=self.root, env=self.env, encoding="utf-8",
                           capture_output=True, timeout=self.timeout, check=False)
        if p.returncode or "warning:" in p.stdout or "warning:" in p.stderr:
            raise RuntimeError((p.stdout + "\n" + p.stderr).strip()[-2000:] or
                               f"Lean exited with status {p.returncode}")
        return p.stdout

    def build(self, modules):
        sources = closure(modules)
        for name, src in sources.items():
            dest = name.replace(".", "/")
            target = self.root / (dest + ".lean")
            digest = sha256(src.encode()).hexdigest()
            if name in self.sources:
                if self.sources[name] != digest:
                    raise RuntimeError("Library changed during the proof run")
                continue
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(src.encode())
            self.invoke("-o", dest + ".olean", dest + ".lean")
            self.sources[name] = digest
        return {key: self.sources[key] for key in sources}

    def check(self, source, index=0):
        if not isinstance(index, int) or index < 0:
            raise ValueError("Expected a candidate number")
        # Only the internal compiler writes terms. Never run a caller's file.
        name = f"Goal{index}.lean"
        (self.root / name).write_bytes(source.encode())
        result = self.invoke("-s131072", "-j1", name)
        return {"compiler": self.version, "submitted_sha256": sha256(source.encode()).hexdigest(),
                "submissions": parse_audit(source, result)}
