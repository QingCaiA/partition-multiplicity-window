"""Clean source replay and kernel axiom audit. Run via lake env python verify.py."""

from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
JOBS = int(os.environ.get("WINDOW_JOBS", "2"))
LEAN = ["lean", "-j2", "-DwarningAsError=true"]


def run(argv, env=None):
    proc = subprocess.run(argv, env=env, encoding="utf-8", errors="replace",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        raise RuntimeError(f"exit={proc.returncode} {argv[0]}: {proc.stdout}")
    return proc.stdout.strip()


def fingerprint(path):
    data = path.read_bytes().replace(b"\r\n", b"\n")
    return sha256(data).hexdigest()


def replay():
    version = run(["lean", "--version"])
    print(version)
    pinned = Path("lean-toolchain").read_text().strip()
    if not pinned.endswith(":v4.19.0") or "version 4.19.0," not in version:
        raise RuntimeError("This replay requires the pinned Lean toolchain")
    manifest = json.loads(Path("lake-manifest.json").read_text())
    for entry in sorted(manifest["packages"], key=lambda e: e["name"]):
        path = Path(manifest["packagesDir"]) / entry["name"]
        rev = run(["git", "-C", path, "rev-parse", "HEAD"])
        if rev != entry["rev"]:
            raise RuntimeError(f"Unexpected revision of {entry['name']}")
        print("PIN", entry["name"], rev)

    files = sorted(Path("Window").glob("*.lean")) + [Path("Window.lean")]
    modules = {str(f.with_suffix("")).replace(os.sep, "."): f for f in files}
    dependencies = {}
    print("SHA256 (UTF-8, LF)")
    for path in [Path("lean-toolchain"), Path("lake-manifest.json"),
                 Path("lakefile.toml"), Path("verify.py"), Path("Replay.lean"), *files, Path("Audit.lean")]:
        print(fingerprint(path), path.as_posix())
    for name, path in modules.items():
        text = path.read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|extern|sorryAx)\b", text):
            raise RuntimeError(f"Forbidden proof construct in {path}")
        dependencies[name] = set(re.findall(r"^import (Window\.\w+)", text, re.M))
    if dependencies["Window"] != set(modules) - {"Window"}:
        raise RuntimeError("Window.lean must import every local proof module")

    with TemporaryDirectory(prefix="window-replay-", dir=ROOT / ".lake") as build:
        out = Path(build)
        (out / "Window").mkdir()
        env = dict(os.environ)
        # Exclude stale local builds. Only the pinned dependencies are reused.
        env["LEAN_PATH"] = os.pathsep.join([str(out)] + [
            str((ROOT / manifest["packagesDir"] / entry["name"] / ".lake/build/lib/lean").resolve())
            for entry in manifest["packages"]
        ])

        def check(name):
            path = modules[name]
            obj = out / path.with_suffix(".olean")
            output = run([*LEAN, "-o", obj, path], env)
            if output or not obj.is_file():
                raise RuntimeError(f"Unexpected compiler output in {name}: {output}")
            return f"PASS lean -j2 -DwarningAsError=true -o <fresh>/{obj.relative_to(out).as_posix()} {path.as_posix()}"

        done = set()
        with ThreadPoolExecutor(max_workers=JOBS) as pool:
            while len(done) < len(modules):
                ready = sorted(n for n, deps in dependencies.items() if n not in done and deps <= done)
                if not ready:
                    raise RuntimeError("Missing dependency or import cycle")
                for result in pool.map(check, ready):
                    print(result)
                done.update(ready)
        print("RUN lean -j2 -DwarningAsError=true --run Replay.lean", *sorted(modules))
        kernel = run([*LEAN, "--run", "Replay.lean", *sorted(modules)], env)
        if "PASS Lean.Environment.replay:" not in kernel:
            raise RuntimeError(kernel)
        print(kernel)
        print("RUN lean -j2 -DwarningAsError=true Audit.lean")
        audit = run([*LEAN, "Audit.lean"], env)
        if not re.search(r"PASS: \d+ named theorem declarations\. All dependencies allowed\.", audit):
            raise RuntimeError(audit)
        print(audit)
    print("PASS kernel replay from project sources and axiom audit")
    print("PASS explicit target checks for both theorems, process and derivative limits,")
    print("     joint independence, occupancy law, lattice and disk estimates.")


if __name__ == "__main__":
    replay()
