#!/usr/bin/env python3
"""
OEIS A262260: Number of triangles formed by the positions of odd numbers
in the first n rows of Pascal's triangle (0-indexed rows 0..n).

This script computes A262260(n) using four independent methods and verifies
that they all agree:
  1. Direct combinatorial counting in Pascal's triangle mod 2.
  2. Original OEIS A, B, C, D recurrence (corrected).
  3. Simplified recurrence: a(n) = a(n-1) + A001316(n) - A001316(n+1)/2.
  4. Closed form via A006046: a(n) = (A006046(n+1) - A001316(n+1) + 1) / 2.

Usage:
    python3 a262260.py        # prints rows 0..50 and verifies all 4 methods
    python3 a262260.py 100    # prints rows 0..100 and verifies all 4 methods
"""

import sys
from typing import List, Tuple


def gould(n: int) -> int:
    """OEIS A001316(n): number of odd entries in row n of Pascal's triangle (2^popcount(n))."""
    return 1 << n.bit_count()


def highest_pow2_le(x: int) -> int:
    """Highest power of 2 less than or equal to x (for x >= 1)."""
    return 1 << (x.bit_length() - 1)


def abcd_coeffs(n: int) -> Tuple[int, int, int, int]:
    """Return the (A, B, C, D) coefficients for row n >= 1 in the OEIS A262260 recurrence."""
    A = gould(n - 1) if n % 2 == 1 else 0
    B = gould(n - 3) if n % 4 == 3 else 0
    C = B - 1 if n % 8 == 7 else 0
    D = gould((n + 1 - highest_pow2_le(n + 1)) // 8) - 1 if n % 8 == 7 else 0
    return A, B, C, D


def delta_combinatorial(n: int) -> int:
    """Count triangles with base on row n directly from Pascal's triangle mod 2.

    By Lucas's theorem, C(r, c) is odd iff (c & r) == c.
    A triangle with top vertex (i, j) and side length d >= 1 (base on row n = i + d)
    is valid iff all three sides consist solely of odd entries:
      - left leg:  (i + t, j)     for 0 <= t <= d
      - base:      (n, j + t)     for 0 <= t <= d
      - right leg: (i + t, j + t) for 0 <= t <= d
    """
    if n % 2 == 0:
        return 0
    count = 0
    for d in range(1, n + 1):
        i = n - d
        for j in range(i + 1):
            if (j & i) != j:
                continue
            if all(
                ((j & (i + t)) == j)
                and (((j + t) & n) == (j + t))
                and (((j + t) & (i + t)) == (j + t))
                for t in range(1, d + 1)
            ):
                count += 1
    return count


def compute_sequences(max_n: int) -> Tuple[List[int], List[int], List[int], List[int]]:
    """Compute A262260(0..max_n) via all four methods."""
    seq_comb: List[int] = []
    seq_abcd: List[int] = []
    seq_simp: List[int] = []
    seq_closed: List[int] = []

    total_comb = 0
    total_abcd = 0
    total_simp = 0
    a006046 = 0  # A006046(n + 1) = sum_{k=0..n} A001316(k)

    for n in range(max_n + 1):
        # 1. Combinatorial
        total_comb += delta_combinatorial(n)
        seq_comb.append(total_comb)

        # 2. Original A, B, C, D recurrence
        if n == 0:
            total_abcd = 0
        elif n == 1:
            total_abcd = 1
        else:
            A, B, C, D = abcd_coeffs(n)
            total_abcd = total_abcd + A + B + C - D
        seq_abcd.append(total_abcd)

        # 3. Simplified recurrence
        if n == 0:
            total_simp = 0
        else:
            total_simp = total_simp + gould(n) - gould(n + 1) // 2
        seq_simp.append(total_simp)

        # 4. Closed form via A006046
        a006046 += gould(n)
        seq_closed.append((a006046 - gould(n + 1) + 1) // 2)

    return seq_comb, seq_abcd, seq_simp, seq_closed


def main() -> None:
    max_n = int(sys.argv[1]) if len(sys.argv) > 1 else 50
    seq_comb, seq_abcd, seq_simp, seq_closed = compute_sequences(max_n)

    assert seq_comb == seq_abcd == seq_simp == seq_closed, "Mismatch between methods!"

    print(f"{'n':>4} {'a(n)':>8} {'A':>6} {'B':>6} {'C':>6} {'D':>6}")
    print("-" * 42)
    for n in range(max_n + 1):
        if n == 0:
            A = B = C = D = 0
        else:
            A, B, C, D = abcd_coeffs(n)
        print(f"{n:4d} {seq_closed[n]:8d} {A:6d} {B:6d} {C:6d} {D:6d}")

    print(f"\nVerified all 4 methods agree for n = 0..{max_n}.")


if __name__ == "__main__":
    main()
