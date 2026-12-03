"""Verify an integer or a PARI/GP primecert ECPP chain using standard Python.

Format: https://pari.math.u-bordeaux.fr/dochtml/html/Arithmetic_functions.html#primecert
"""

import argparse
import json
from math import gcd
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def prime64(n):
    # The first strong pseudoprime to all 12 bases exceeds 2**64.
    # Sorenson & Webster, https://doi.org/10.1090/mcom/3134
    require(type(n) is int and 2 <= n < 2**64, "terminal prime out of range")
    odd_part = n - 1
    twos = 0
    while odd_part % 2 == 0:
        twos += 1
        odd_part //= 2
    for base in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == base:
            return
        require(n % base != 0, "terminal number is composite")
        residue = pow(base, odd_part, n)
        if residue in (1, n - 1):
            continue
        for _ in range(twos - 1):
            residue = residue * residue % n
            if residue == n - 1:
                break
        else:
            raise ValueError("terminal number is composite")


def multiply(k, point, a, n):
    """Left-to-right scalar multiplication, returning Jacobian (X,Y,Z) or None.

    An affine result is (X/Z²,Y/Z³) when Z is a unit. The formulas multiply
    every new denominator by the old Z. A single gcd at each exceptional
    branch or at return therefore checks all denominators since the last
    occurrence of infinity, over every prime divisor of n simultaneously.
    """
    px, py = point
    result = None
    for bit in bin(k)[2:]:
        if result is not None:
            x, y, z = result
            if y == 0:
                require(gcd(z, n) == 1, "nonunit before vertical tangent")
                result = None
            else:
                yy = y*y % n
                zz = z*z % n
                span = 4*x*yy % n
                slope = (3*x*x + a*(zz*zz % n)) % n
                new_x = (slope*slope - 2*span) % n
                result = (new_x, (slope*(span-new_x)-8*yy*yy) % n, (2*y*z) % n)
        if bit == "0":
            continue
        if result is None:
            result = (px, py, 1)
            continue
        x, y, z = result
        zz = z*z % n
        dx = (px*zz-x) % n
        scaled_y = ((py*z % n)*zz) % n
        dy = (scaled_y-y) % n
        if dx == 0:
            require(gcd(z, n) == 1, "nonunit before exceptional addition")
            if (scaled_y+y) % n == 0:
                result = None
            else:
                require(dy == 0, "incompatible equal x coordinates")
                # Same affine point as the fixed addend. Its tangent is finite
                # at every prime divisor if the denominator is a unit.
                inv = pow(2*py, -1, n)
                slope = (3*px*px+a)*inv % n
                new_x = (slope*slope-2*px) % n
                result = (new_x, (slope*(px-new_x)-py) % n, 1)
        else:
            dx2 = dx*dx % n
            dx3 = dx*dx2 % n
            span = x*dx2 % n
            new_x = (dy*dy-dx3-2*span) % n
            result = (new_x, (dy*(span-new_x)-y*dx3) % n, (z*dx) % n)
    if result is not None:
        require(gcd(result[2], n) == 1, "nonunit in final Jacobian denominator")
    return result


def verify_certificate(cert, expected):
    """Return the proven prime if the complete certificate proves expected."""
    require(type(expected) is int and expected > 1, "invalid expected integer")
    if type(cert) is int:
        require(cert == expected, "root number mismatch")
        prime64(cert)
        return expected
    require(isinstance(cert, list) and cert, "empty ECPP chain")
    wanted = expected
    for level, row in enumerate(cert, 1):
        try:
            require(isinstance(row, list) and len(row) == 5, "invalid row")
            n, trace, cofactor, a, point = row
            require(all(type(v) is int for v in row[:4]), "invalid curve parameters")
            require(n == wanted and n > 3 and gcd(n, 6) == 1, "invalid chain link")
            require(trace*trace < 4*n and cofactor > 0, "invalid trace or cofactor")
            q, remainder = divmod(n + 1 - trace, cofactor)
            require(remainder == 0 and q > 1, "cofactor does not divide order")
            # Exact equivalent of q > (n**(1/4)+1)**2 for q>1.
            gap = (q-1)**2 - n
            require(gap > 0 and gap**2 > 16*n*q, "Hasse order bound too weak")
            require(isinstance(point, list) and len(point) == 2 and
                    all(type(v) is int for v in point), "invalid affine point")
            x, y = (v % n for v in point)
            a %= n
            b = (y*y-x*x*x-a*x) % n
            require(gcd(4*pow(a, 3, n)+27*b*b, n) == 1, "singular curve")
            multiple = multiply(cofactor, (x,y), a, n)
            require(multiple is not None, "cofactor kills the point")
            xx, yy, zz = multiple
            inverse = pow(zz, -1, n)
            inverse2 = inverse*inverse % n
            affine = (xx*inverse2 % n, yy*(inverse2*inverse % n) % n)
            require(multiply(q, affine, a, n) is None, "q does not kill the point")
            wanted = q
        except ValueError as exc:
            raise ValueError(f"ECPP level {level}: {exc}") from exc
    prime64(wanted)
    return expected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--expected", type=int, help="also bind the proof to this integer")
    args = parser.parse_args()
    try:
        chain = json.loads(args.certificate.read_text(encoding="utf-8"))
        candidate = args.expected
        if candidate is None:
            candidate = chain if type(chain) is int else chain[0][0]
        verify_certificate(chain, candidate)
        print(f"Verified prime: {candidate}")
    except (ValueError, TypeError, IndexError, KeyError, OSError) as exc:
        parser.exit(1, f"Invalid certificate: {exc}\n")
