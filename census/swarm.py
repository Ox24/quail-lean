"""Parallel blind catalogue trial. Default to an offline replay of saved replies."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess

from . import codex
from .cover import certificate
from .domain import Task, balanced, evaluate, signature, spectrum, verify
from .evidence import support
from .lean import check, declaration, read
from .probes import codes, decode, plan
from .runtime import ROOT, digest, pack, write


def make_prompt(n, r, length):
    if any(type(x) is not int for x in (n, r, length)) or not (1 <= r < n <= 64
            and n <= length <= 512):
        raise ValueError("Choose 1 <= r < n <= 64 and n <= length <= 512")
    if (n, r, length) == (7, 5, 15):
        return read(ROOT / "data/swarm-prompt.txt").strip()
    return (f"Find five words of length exactly {length} on the alphabet 0 through {n-1}. "
            f"Each word must use every letter at least once. Start each of the {n} states "
            f"0 through {n-1} at itself. Read a word from left to right. Letter i changes "
            f"current value i to (i+1) mod {n} and leaves all other values unchanged. The "
            f"resulting transformation must have exactly {r} distinct outputs. Seek as many "
            "different profiles as possible among your five valid words. A profile counts how "
            "many states return to themselves after k applications of the whole transformation "
            "for each positive k. Two profiles differ if any of these counts differ. Return JSON "
            "with one key words containing five arrays of integers. Use no tools or files.")


def collect(prompt, count):
    if not 1 <= count <= 8:
        raise ValueError("Choose one to eight agents")

    def job(i):
        source = chr(65+i)
        try:
            words, model = codex.request(prompt, "words", {"type": "array", "items": codex.WORD},
                                         timeout=480)
            if type(words) is not list or any(type(w) is not list or
                    any(type(x) is not int for x in w) for w in words):
                raise ValueError("Invalid word list")
            return {"source": source, "model": model, "words": words}
        except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as error:
            # Keep diagnostics categorical. Console transcripts may contain local paths.
            return {"source": source, "failure": type(error).__name__, "words": []}
    with ThreadPoolExecutor(max_workers=count) as pool:
        return list(pool.map(job, range(count)))


def analyze(n, r, length, replies):
    if len({x["source"] for x in replies}) != len(replies):
        raise ValueError("Repeated source identifier")
    target = spectrum(n, r, length)
    keys = codes(target["quotas_by_period_from_1"])
    schedule = plan(n, r, length)
    rows, by_code, accepted, images, evidence = [], {}, [], set(), []
    for reply in replies:
        src = reply["source"]
        for i, word in enumerate(reply["words"], 1):
            row = {"source": src, "index": i}
            rows.append(row)
            try:
                if len(word) != length:
                    raise ValueError("Wrong length")
                image = evaluate(n, word)
                if len(set(image)) != r:
                    raise ValueError("Wrong rank")
                if r >= 7:
                    answers = []
                    current = list(range(n))
                    for k in range(1, r+1):
                        current = [image[x] for x in current]
                        if k in schedule["probes"]:
                            answers.append(sum(j == y for j, y in enumerate(current)))
                    row["observations"] = answers
                    a, q = decode(schedule, answers)
                    if signature(image) != (r, a, q):
                        raise RuntimeError("Probe decoding differs from the cycle decomposition")
                else:
                    _, a, q = signature(image)
                t = Task(n, r, a, q)
                verify(t, word)
            except ValueError as exc:
                row["error"] = str(exc)
                continue
            key = a, q
            if key not in keys:
                raise RuntimeError("Valid word outside the catalogue")
            row.update(code=key, image=image)
            images.add(image)
            accepted.append((t, word))
            evidence.append((src, key, key))
            by_code.setdefault(key, []).append((word, src))
    (distinct, shared), = support(evidence)
    missing = [key for key in keys if key not in by_code]
    if distinct != len(keys)-len(missing):
        raise RuntimeError("Counts disagree")
    counts = {"attempted": len(rows), "valid": len(accepted),
              "words": len({tuple(w) for _, w in accepted}), "maps": len(images),
              "profiles": distinct, "shared": shared, "available": len(keys)}
    complete, sources = [], []
    for a, q in keys:
        t = Task(n, r, a, q)
        if (a, q) in by_code:
            w, src = min(by_code[a, q])
        else:
            w, src = balanced(t), "repair"
            w = [w[0]] * (length-len(w)) + w
        verify(t, w)
        if len(w) != length:
            raise RuntimeError("Bad padding")
        complete.append((a, q, w))
        sources.append(src)
    head = certificate(n, r, length, complete).replace("open Census.Catalogue",
                                                       "open Census Census.Catalogue")
    statement = head + "\n" + "\n".join(declaration(t, w, i)
                                        for i, (t, w) in enumerate(accepted))
    return {"target": target, "reply_sha256": digest(replies), "assessments": rows,
            "model_counts": counts, "missing_before_repair": missing,
            "final_sources": sources, "catalogue": complete}, statement


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--codex-agents", type=int, help="Opt in to this many hosted CLI calls")
    mode.add_argument("--replay", type=Path, help="Path to previously collected replies")
    parser.add_argument("--task", nargs=3, type=int, default=(7,5,15), metavar=("N","R","LENGTH"))
    parser.add_argument("--out", type=Path, default=Path("runs/swarm.json"))
    parser.add_argument("--lean", help="Lean 4.19.0 executable")
    args = parser.parse_args()
    prompt = make_prompt(*args.task)
    if args.codex_agents is not None:
        replies = collect(prompt, args.codex_agents)
        write(args.out.with_suffix(".replies.json"), replies)
    else:
        defaults = {(7,5,15): "swarm", (17,12,60): "stress"}
        if args.replay is None and tuple(args.task) not in defaults:
            parser.error("Choose --replay or --codex-agents for a new task.")
        replies = json.loads(read(args.replay or ROOT / "data" /
                                  (defaults[tuple(args.task)]+".replies.json")))
    result, statement = analyze(*args.task, replies)
    result["prompt_sha256"] = digest(prompt)
    result["assurance"] = "Python replay"
    write(args.out, result)
    args.out.with_suffix(".lean").write_text(statement, encoding="utf-8", newline="\n")
    print("Agent results", pack(result["model_counts"]), flush=True)
    print("Missing before repair", result["missing_before_repair"], flush=True)
    if args.lean:
        result["audit"] = check(args.lean, statement)
        result["assurance"] = "Lean checked"
        write(args.out, result)
        print("Lean checked the catalogue and", len(result["audit"]["submissions"])-1, "words")


if __name__ == "__main__":
    main()
