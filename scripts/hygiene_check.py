#!/usr/bin/env python3
"""
Static hygiene and zero-cheating gate for `shannon-investigations`.

Fails if any Lean file contains forbidden proof escapes (`sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`) or if any tracked
text file leaks machine-local absolute paths (`/Users/`).
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

FORBIDDEN_LEAN_PATTERNS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\b", re.MULTILINE)),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("unsafe", re.compile(r"^\s*unsafe\b", re.MULTILINE)),
    ("partial", re.compile(r"^\s*(?:private\s+|protected\s+)?partial\b", re.MULTILINE)),
    ("implemented_by", re.compile(r"@\[.*implemented_by")),
    ("extern", re.compile(r"@\[.*extern")),
]

LOCAL_PATH_PATTERN = re.compile(r"/Users/[A-Za-z0-9._-]+/")


def strip_lean_comments(text: str) -> str:
    # Remove block comments /- ... -/ and line comments -- ...
    out = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    out = re.sub(r"--[^\n]*", "", out)
    return out


def main() -> int:
    repo_root = Path(__file__).resolve().parent.parent
    errors: list[str] = []

    lean_files = sorted((repo_root / "lean").rglob("*.lean"))
    if not lean_files:
        errors.append("No .lean files found under lean/")

    for path in lean_files:
        raw = path.read_text(encoding="utf-8")
        code = strip_lean_comments(raw)
        rel = path.relative_to(repo_root)
        for label, pat in FORBIDDEN_LEAN_PATTERNS:
            if pat.search(code):
                errors.append(f"{rel}: forbidden Lean construct `{label}` detected")

    # Scan all repository text files (excluding .git and .lake) for local path leaks
    text_exts = {".lean", ".md", ".py", ".json", ".toml", ".html", ".css", ".js", ".tex"}
    for path in sorted(repo_root.rglob("*")):
        if any(part in {".git", ".lake"} for part in path.parts):
            continue
        if path.is_file() and path.suffix in text_exts:
            rel = path.relative_to(repo_root)
            raw = path.read_text(encoding="utf-8")
            if LOCAL_PATH_PATTERN.search(raw):
                errors.append(f"{rel}: machine-local path leak `/Users/...` detected")

    if errors:
        print("HYGIENE CHECK FAILED:")
        for e in errors:
            print(f"  - {e}")
        return 1

    print(f"HYGIENE CHECK PASSED ({len(lean_files)} Lean files audited, 0 forbidden tokens, 0 path leaks).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
