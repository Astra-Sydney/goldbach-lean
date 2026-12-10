#!/usr/bin/env python3
"""Static check ensuring Lean source files contain no sorry, admit, native_decide, or custom axioms
outside comments.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

FORBIDDEN = re.compile(r"\b(?:sorry|admit|native_decide)\b|(?:^|\n)\s*axiom\b")


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if ch == "/" and nxt == "-":
                block_depth = 1
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            elif ch == '"':
                in_string = True
                i += 1
            else:
                out.append(ch)
                i += 1

    if block_depth != 0:
        raise ValueError("Unclosed block comment `/-` detected")
    return "".join(out)


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    lean_files = sorted(
        list((root / "Goldbach").rglob("*.lean"))
        + [root / "Goldbach.lean", root / "Main.lean"]
    )
    failures: list[str] = []

    for path in lean_files:
        raw = path.read_text(encoding="utf-8")
        try:
            code = strip_lean_comments(raw)
        except ValueError as exc:
            failures.append(f"{path.relative_to(root)}: {exc}")
            continue
        for match in FORBIDDEN.finditer(code):
            line_no = code.count("\n", 0, match.start()) + 1
            token = match.group(0).strip()
            failures.append(f"{path.relative_to(root)}:{line_no}: forbidden token `{token}`")

    if failures:
        for item in failures:
            print(f"ERROR: {item}", file=sys.stderr)
        return 1

    print(f"OK: audited {len(lean_files)} Lean files (0 sorry/admit/native_decide/axiom).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
