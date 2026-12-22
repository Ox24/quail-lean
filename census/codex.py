"""Opt-in Codex CLI proposer. Only the public integer task enters the prompt."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from .domain import optimum


def prompt(t, reason=None):
    text = (f"Construct one word w over 0..{t.n-1}. Use every letter. Start with the identity "
            f"on {t.n} states. Read left to right. Letter i replaces current value i by "
            f"(i+1) mod {t.n} and leaves all others unchanged. The resulting map must "
            f"have exactly {t.r} distinct images and exactly {t.a} cycles, "
            f"all of length {t.q}. Aim for length {optimum(t)}. "
            "Return JSON with one key word, an array of integers. Use no tools or files.")
    if reason:
        text += " The previous proposal failed the independent check. " + reason
    return text


def request(instruction, key, payload, timeout=240):
    path = shutil.which("codex.exe") if os.name == "nt" else None
    path = path or shutil.which("codex")
    if not path:
        raise FileNotFoundError("Install and sign in to Codex CLI for --codex.")
    schema = {"type": "object", "additionalProperties": False, "required": [key],
              "properties": {key: payload}}
    with tempfile.TemporaryDirectory(prefix="census-proposer-") as tmp:
        root = Path(tmp)
        (root / "schema.json").write_text(json.dumps(schema), encoding="utf-8")
        args = [path, "exec", "--ephemeral", "--skip-git-repo-check", "--sandbox", "read-only",
                "--ignore-user-config", "--output-schema", "schema.json",
                "--output-last-message", "reply.json", "-"]
        model = os.environ.get("CENSUS_CODEX_MODEL")
        if model:
            if not re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9._-]{0,80}", model):
                raise ValueError("Invalid model name")
            args[-1:-1] = ["--model", model]
        run = subprocess.run(args, cwd=root, input=instruction, capture_output=True,
                             encoding="utf-8", errors="replace", timeout=timeout, check=False)
        if run.returncode:
            # Do not publish console logs or local account details.
            if "model_not_found" in run.stderr:
                raise RuntimeError("Unavailable CLI model. Set CENSUS_CODEX_MODEL to an accessible model.")
            raise RuntimeError(f"Codex CLI exited {run.returncode}. Check local login and CLI flags.")
        reply = root / "reply.json"
        if reply.stat().st_size > 65536:
            raise ValueError("Oversized proposer message")
        result = json.loads(reply.read_text(encoding="utf-8"))
        if not isinstance(result, dict) or set(result) != {key}:
            raise ValueError("Expected a single JSON field")
        # Save only a public model identifier if the CLI discloses one.
        match = re.search(r"^model:\s*((?:gpt-|o[1-9])[a-zA-Z0-9._-]*)\s*$",
                          run.stderr, re.MULTILINE)
        return result[key], match.group(1) if match else "unreported"


WORD = {"type": "array", "items": {"type": "integer"}}


def propose(t, reason=None):
    return request(prompt(t, reason), "word", WORD)[0]
