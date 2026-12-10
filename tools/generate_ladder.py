#!/usr/bin/env python3
"""Generate and independently cross-check:
1. Extended Strong Goldbach witness table up to 4002 (`Goldbach/WitnessData.lean`)
2. Certified Prime Ladder reaching WeakGoldbachUpTo 1_000_000 (`Goldbach/LadderData.lean`)
3. Exact unordered Goldbach representation counts r2(n) for sample checkpoints.
"""

from __future__ import annotations

import math
from pathlib import Path


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    limit = math.isqrt(n)
    while d <= limit:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def minimal_goldbach_prime(n: int) -> int:
    if is_prime(2) and is_prime(n - 2):
        return 2
    p = 3
    while 2 * p <= n:
        if is_prime(p) and is_prime(n - p):
            return p
        p += 2
    raise RuntimeError(f"Counterexample at {n}")


def goldbach_count(n: int) -> int:
    return sum(1 for p in range(2, n // 2 + 1) if is_prime(p) and is_prime(n - p))


def build_prime_ladder(start_prime: int, target_weak_bound: int, base_m: int) -> list[int]:
    """Build a greedy minimal ladder of odd primes p_1 < p_2 < ... < p_k
    such that each step <= base_m - 4 and p_k + base_m >= target_weak_bound.
    """
    gap = base_m - 4
    ladder: list[int] = []
    prev = start_prime
    while prev + base_m < target_weak_bound:
        cand = prev + gap
        if cand % 2 == 0:
            cand -= 1
        while cand > prev and not is_prime(cand):
            cand -= 2
        if cand <= prev:
            raise RuntimeError(f"No prime found in ({prev}, {prev + gap}]")
        assert cand % 2 == 1 and is_prime(cand) and prev < cand <= prev + gap
        ladder.append(cand)
        prev = cand
    return ladder


def format_list(vals: list[int], per_line: int = 10) -> str:
    rows = []
    for i in range(0, len(vals), per_line):
        rows.append("  " + ", ".join(str(x) for x in vals[i : i + per_line]))
    return "[\n" + ",\n".join(rows) + "\n]"


def main() -> None:
    root = Path(__file__).resolve().parent.parent

    # 1. Generate WitnessData.lean for [4, 4002] in chunks of 50 even numbers (40 chunks)
    lines = [
        "/-!",
        "# Precomputed Minimal Goldbach Prime Witnesses (`[4, 4002]`)",
        "",
        "Auto-generated untrusted hint data verified inside Lean 4's kernel",
        "in `Goldbach/Verified.lean` with zero extra axioms.",
        "-/",
        "",
        "namespace Goldbach",
        "namespace WitnessData",
        "",
    ]
    w_chunks: list[tuple[int, int, str]] = []
    cur = 4
    while cur <= 4002:
        hi = min(4002, cur + 98)
        ws = [minimal_goldbach_prime(n) for n in range(cur, hi + 1, 2)]
        for i, p in enumerate(ws):
            n = cur + 2 * i
            assert is_prime(p) and is_prime(n - p)
        name = f"w_{cur}_{hi}"
        w_chunks.append((cur, hi, name))
        lines.append(f"def {name} : List Nat := {format_list(ws, 10)}")
        lines.append("")
        cur = hi + 2
    lines.extend(["end WitnessData", "end Goldbach", ""])
    (root / "Goldbach" / "WitnessData.lean").write_bytes("\n".join(lines).encode("utf-8"))
    print(f"Wrote WitnessData.lean ({len(w_chunks)} chunks covering [4, 4002])")

    # 2. Generate prime ladder for WeakGoldbachUpTo 1_000_000 with base M = 4000
    ladder = build_prime_ladder(start_prime=3, target_weak_bound=1_000_000, base_m=4000)
    print(
        f"Built prime ladder: {len(ladder)} primes, start=3, last={ladder[-1]}, "
        f"reaches={ladder[-1] + 4000}"
    )

    # Split into chunks of 10 primes each so every Lean theorem stays far under default maxHeartbeats
    chunk_size = 10
    l_lines = [
        "/-!",
        "# Precomputed Odd Prime Ladder for `WeakGoldbachUpTo 1,000,000`",
        "",
        f"Contains {len(ladder)} odd primes starting after `3` with consecutive gaps `≤ 3996`,",
        f"ending at `{ladder[-1]}` (covering all odd integers up to `{ladder[-1] + 4000} ≥ 1,000,000`).",
        "All entries are verified inside Lean 4's kernel by `Goldbach/WeakMillion.lean`.",
        "-/",
        "",
        "namespace Goldbach",
        "namespace LadderData",
        "",
    ]
    l_chunks: list[tuple[int, int, str]] = []
    prev = 3
    for idx in range(0, len(ladder), chunk_size):
        sub = ladder[idx : idx + chunk_size]
        cname = f"l_{idx // chunk_size + 1}"
        end_p = sub[-1]
        l_chunks.append((prev, end_p, cname))
        l_lines.append(f"/-- Ladder chunk {idx // chunk_size + 1}: `prev = {prev} -> {end_p}` ({len(sub)} primes). -/")
        l_lines.append(f"def {cname} : List Nat := {format_list(sub, 5)}")
        l_lines.append("")
        prev = end_p
    l_lines.extend(["end LadderData", "end Goldbach", ""])
    (root / "Goldbach" / "LadderData.lean").write_bytes("\n".join(l_lines).encode("utf-8"))
    print(f"Wrote LadderData.lean ({len(l_chunks)} chunks of <= {chunk_size} primes)")

    # Print exact chunk metadata for WeakMillion.lean generation
    print("LADDER_CHUNKS:", l_chunks)

    # 3. Print exact Goldbach counts for sample values
    for sample in [4, 6, 10, 20, 50, 100, 200, 500, 1000]:
        print(f"goldbachCount({sample}) = {goldbach_count(sample)}")

    # 4. Print new minimal prime records in (2000, 4000]
    best = 73
    for n in range(2002, 4002, 2):
        p = minimal_goldbach_prime(n)
        if p > best:
            best = p
            print(f"NEW RECORD: n={n}, p(n)={p}, q={n - p}")


if __name__ == "__main__":
    main()
