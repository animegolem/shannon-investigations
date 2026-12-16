#!/usr/bin/env python3
"""
Strict Lean 4 verification harness for `shannon-investigations`.

Verifies every module listed in `lean/MANIFEST.json`:
  1. Compiles all Statement and Proof modules in topological order with `-DwarningAsError=true`.
  2. Checks exact kernel type-identity between every public statement `Prop` and its proof witness.
  3. Extracts `#print axioms` for every verified theorem and enforces the strict whitelist:
     `{propext, Classical.choice, Quot.sound}` only (no `sorryAx`, no custom axioms, no `Lean.ofReduceBool`).
  4. Runs `scripts/hygiene_check.py`.

Usage:
  # Standalone (when Mathlib is fetched in this repo):
  python3 scripts/verify_lean.py

  # Fast local verification reusing a prebuilt Mathlib at the exact pinned commit:
  python3 scripts/verify_lean.py --mathlib-root /path/to/prebuilt/lake/project
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def run_cmd(cmd: list[str], cwd: Path, env: dict[str, str], stdin_text: str | None = None) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        env=env,
        input=stdin_text,
        text=True,
        capture_output=True,
    )
    return proc


def module_to_relpath(mod: str) -> Path:
    return Path(*mod.split("."))


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify all Lean 4 modules in shannon-investigations.")
    parser.add_argument(
        "--mathlib-root",
        type=Path,
        default=None,
        help="Optional prebuilt Lake project root matching lean-toolchain and Mathlib revision.",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    manifest_path = repo_root / "lean" / "MANIFEST.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    # 1. Hygiene gate first
    hygiene_proc = subprocess.run(
        [sys.executable, "-E", "-S", "-B", str(repo_root / "scripts" / "hygiene_check.py")],
        text=True,
        capture_output=True,
    )
    if hygiene_proc.returncode != 0:
        print("HYGIENE CHECK FAILED:")
        print(hygiene_proc.stdout)
        print(hygiene_proc.stderr)
        return 1
    print(hygiene_proc.stdout.strip())

    # 2. Resolve Lake environment
    lake_cwd = args.mathlib_root.resolve() if args.mathlib_root else repo_root
    toolchain = (repo_root / "lean-toolchain").read_text(encoding="utf-8").strip()
    if args.mathlib_root:
        other_tc = (lake_cwd / "lean-toolchain").read_text(encoding="utf-8").strip()
        if other_tc != toolchain:
            print(f"ERROR: toolchain mismatch: repo={toolchain!r} vs mathlib-root={other_tc!r}")
            return 1

    # Query lake env for base LEAN_PATH and PATH
    env_probe = run_cmd(["lake", "env", "printenv", "LEAN_PATH"], cwd=lake_cwd, env=os.environ.copy())
    if env_probe.returncode != 0:
        print("ERROR: failed to query `lake env printenv LEAN_PATH`:")
        print(env_probe.stderr)
        return 1
    base_lean_path = env_probe.stdout.strip()

    modules: list[str] = manifest["modules"]
    claims: list[dict[str, str]] = manifest["verified_claims"]

    with tempfile.TemporaryDirectory(prefix="shannon_lean_build_") as tmp:
        build_dir = Path(tmp)
        env = os.environ.copy()
        env["LEAN_PATH"] = f"{build_dir}:{base_lean_path}" if base_lean_path else str(build_dir)

        print(f"Toolchain: {toolchain}")
        print(f"Lake env root: {lake_cwd.name}")
        print(f"Compiling {len(modules)} Lean modules with -DwarningAsError=true ...")

        for mod in modules:
            src = repo_root / "lean" / module_to_relpath(mod).with_suffix(".lean")
            if not src.exists():
                print(f"ERROR: missing Lean source {src}")
                return 1
            olean = build_dir / module_to_relpath(mod).with_suffix(".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            cmd = [
                "lake",
                "env",
                "lean",
                "-DwarningAsError=true",
                f"--root={repo_root / 'lean'}",
                "-o",
                str(olean),
                str(src),
            ]
            res = run_cmd(cmd, cwd=lake_cwd, env=env)
            if res.returncode != 0:
                print(f"COMPILE FAILED on {mod}:")
                print(res.stdout)
                print(res.stderr)
                return 1
            digest = sha256_file(src)[:12]
            print(f"  [OK] {mod} (sha256={digest}...)")

        # 3. Kernel statement-match + axiom check
        audit_lines = ["import ShannonInvestigations", ""]
        for i, claim in enumerate(claims):
            stmt = claim["statement"]
            thm = claim["theorem"]
            audit_lines.append(f"example : {stmt} := {thm}")
            audit_lines.append(f"#print axioms {thm}")
        audit_src = "\n".join(audit_lines) + "\n"

        audit_res = run_cmd(
            ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
            cwd=lake_cwd,
            env=env,
            stdin_text=audit_src,
        )
        if audit_res.returncode != 0:
            print("STATEMENT-MATCH / AXIOM AUDIT FAILED:")
            print(audit_res.stdout)
            print(audit_res.stderr)
            return 1

        axiom_re = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.DOTALL)
        no_axiom_re = re.compile(r"'([^']+)' does not depend on any axioms")
        found_axioms: dict[str, set[str]] = {}

        for m in axiom_re.finditer(audit_res.stdout):
            name, raw = m.group(1), m.group(2)
            axs = {a.strip() for a in raw.split(",") if a.strip()}
            found_axioms[name] = axs
        for m0 in no_axiom_re.finditer(audit_res.stdout):
            found_axioms[m0.group(1)] = set()

        print(f"Auditing {len(claims)} public claims (statement match + axiom whitelist) ...")
        for claim in claims:
            thm = claim["theorem"]
            if thm not in found_axioms:
                print(f"ERROR: `#print axioms` output missing for {thm}")
                print(audit_res.stdout)
                return 1
            bad = found_axioms[thm] - ALLOWED_AXIOMS
            if bad:
                print(f"ERROR: forbidden axioms in {thm}: {sorted(bad)}")
                return 1
            print(f"  [VERIFIED] {claim['id']}: {thm} : {claim['statement']}  axioms={sorted(found_axioms[thm])}")

    print("ALL LEAN VERIFICATION GATES PASSED (EXIT 0).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
