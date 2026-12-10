#!/usr/bin/env python3
"""Generate and independently verify Pratt primality certificate trees for Lean 4.

Uses Pollard's rho + deterministic Miller-Rabin (for fast certificate search in Python),
then independently verifies every generated tree with the EXACT Lean `PrattCert.check`
semantics before writing `Goldbach/GiantPrimes.lean`.
"""

from __future__ import annotations

import math
import random
from pathlib import Path

SMALL_LIMIT = 5000


def is_prime_mr(n: int) -> bool:
    if n < 2:
        return False
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small_primes:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small_primes:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def pollard_rho(n: int) -> int:
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    rng = random.Random(n ^ 0x5DEECE66D)
    while True:
        c = rng.randrange(1, n)
        x = rng.randrange(2, n)
        y = x
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d


def factorize(n: int) -> dict[int, int]:
    factors: dict[int, int] = {}

    def rec(m: int) -> None:
        if m == 1:
            return
        if is_prime_mr(m):
            factors[m] = factors.get(m, 0) + 1
            return
        # Quick small trial division first
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
            if m % p == 0:
                factors[p] = factors.get(p, 0) + 1
                rec(m // p)
                return
        d = pollard_rho(m)
        rec(d)
        rec(m // d)

    rec(n)
    return dict(sorted(factors.items()))


def build_pratt_cert(p: int) -> tuple:
    """Return ('small', p) or ('lucas', p, a, [(subcert, exp), ...])."""
    assert is_prime_mr(p), f"{p} is not prime!"
    if p <= SMALL_LIMIT:
        return ("small", p)
    facs = factorize(p - 1)
    # Find smallest Lucas primitive root witness a >= 2
    a = 2
    while True:
        if pow(a, p - 1, p) == 1 and all(pow(a, (p - 1) // q, p) != 1 for q in facs):
            break
        a += 1
    subcerts = [(build_pratt_cert(q), e) for q, e in facs.items()]
    return ("lucas", p, a, subcerts)


# Exact simulation of Lean's isPrimeWheel + powMod + PrattCert.check
def lean_is_prime_wheel(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def lean_pow_mod(a: int, e: int, m: int) -> int:
    assert e < (1 << 128)
    return pow(a, e, m)


def lean_check_cert(cert: tuple) -> int:
    """Returns prime p if Lean's PrattCert.check returns true; raises otherwise."""
    if cert[0] == "small":
        p = cert[1]
        assert lean_is_prime_wheel(p), f"small wheel failed for {p}"
        return p
    _, p, a, factors = cert
    assert 2 <= p < (1 << 128)
    assert lean_pow_mod(a, p - 1, p) == 1
    prod = 1
    for sub, e in factors:
        q = lean_check_cert(sub)
        assert lean_pow_mod(a, (p - 1) // q, p) != 1
        prod *= q ** e
    assert prod == p - 1
    return p


def format_cert(cert: tuple, indent: int = 2) -> str:
    sp = " " * indent
    if cert[0] == "small":
        return f"(.small {cert[1]})"
    _, p, a, factors = cert
    if not factors:
        return f"(.lucas {p} {a} .nil)"
    lines = [f"(.lucas {p} {a}"]
    cur_indent = indent + 2
    for sub, e in factors:
        sub_str = format_cert(sub, cur_indent + 2)
        lines.append(f"{' ' * cur_indent}(.cons {sub_str} {e}")
        cur_indent += 2
    lines.append(f"{' ' * cur_indent}.nil" + ")" * len(factors) + ")")
    return "\n".join(lines)


def find_goldbach_pair(n: int) -> tuple[int, int]:
    """Find smallest odd prime p such that n - p is prime."""
    p = 3
    while p <= n // 2:
        if is_prime_mr(p) and is_prime_mr(n - p):
            return p, n - p
        p += 2
    raise RuntimeError(f"No pair found for {n}")


def main() -> None:
    root = Path(__file__).resolve().parent.parent

    targets: list[tuple[str, str, int]] = [
        ("cert_1e9_7", "prime_1e9_plus_7", 10**9 + 7),
        ("cert_1e12_39", "prime_1e12_plus_39", 10**12 + 39),
        ("cert_mersenne_61", "prime_mersenne_61", (1 << 61) - 1),
    ]

    gb_targets: list[tuple[str, int]] = [
        ("4e18_plus_2", 4 * 10**18 + 2),
        ("1e20", 10**20),
    ]

    lines = [
        "import Goldbach.Pratt",
        "",
        "/-!",
        "# Kernel-Certified Giant Primes & Ultra-Scale Goldbach Decompositions",
        "",
        "Every theorem below is verified directly inside Lean 4's trusted kernel via",
        "`PrattCert.sound` and `by decide` (zero `sorry`, zero `native_decide`):",
        "",
        "- `prime_1e9_plus_7`: `10^9 + 7` is prime",
        "- `prime_1e12_plus_39`: `10^12 + 39` is prime",
        "- `prime_mersenne_61`: the 9th Mersenne prime `2^61 - 1 = 2305843009213693951` is prime",
        "- `goldbach_4e18_plus_2`: `4 * 10^18 + 2` (above the `4 × 10^18` record!) is a sum of two primes",
        "- `goldbach_1e20`: `10^20` is a sum of two primes",
        "-/",
        "",
        "namespace Goldbach",
        "",
    ]

    for cname, tname, p in targets:
        cert = build_pratt_cert(p)
        assert lean_check_cert(cert) == p
        print(f"Certified prime {tname} = {p}")
        lines.append(f"def {cname} : PrattCert :=")
        lines.append(f"  {format_cert(cert, 2)}")
        lines.append("")
        lines.append(f"theorem {tname} : IsPrime {p} :=")
        lines.append(f"  PrattCert.sound {cname} (by decide)")
        lines.append("")

    for label, n in gb_targets:
        p, q = find_goldbach_pair(n)
        cert_p = build_pratt_cert(p)
        cert_q = build_pratt_cert(q)
        assert lean_check_cert(cert_p) == p
        assert lean_check_cert(cert_q) == q
        assert p + q == n
        print(f"Certified Goldbach {label}: {n} = {p} + {q}")
        lines.append(f"def cert_gb_{label}_q : PrattCert :=")
        lines.append(f"  {format_cert(cert_q, 2)}")
        lines.append("")
        lines.append(f"theorem prime_gb_{label}_p : IsPrime {p} := by decide")
        lines.append(f"theorem prime_gb_{label}_q : IsPrime {q} :=")
        lines.append(f"  PrattCert.sound cert_gb_{label}_q (by decide)")
        lines.append("")
        lines.append(f"/-- `{n} = {p} + {q}` is a kernel-certified Goldbach decomposition. -/")
        lines.append(f"theorem goldbach_{label} : IsGoldbach {n} :=")
        lines.append(f"  ⟨{p}, {q}, prime_gb_{label}_p, prime_gb_{label}_q, by decide⟩")
        lines.append("")

    lines.append("end Goldbach")
    lines.append("")
    out = root / "Goldbach" / "GiantPrimes.lean"
    out.write_bytes("\n".join(lines).encode("utf-8"))
    print(f"Wrote {out} ({out.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
