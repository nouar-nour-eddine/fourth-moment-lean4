#!/usr/bin/env python3
"""Remark 10.3 of the fourth-moment paper (prime modulus), checked in exact rational arithmetic.

    python3 -I -B tools/check_prime_remark.py

For every prime p < 60 and every 0 <= h < p, with the definitions of `FourthMomentZ/Defs.lean`
(`reducedResiduesCount` and `m_moment`, here for a prime modulus p)

    count(p, h, n) = #{1 <= m <= h : gcd(m + n, p) = 1},
    m_k(p; h)      = sum over 1 <= n <= p of (count(p, h, n) - (p - 1)/p * h)^k,

and u = (h/p)(1 - h/p), the script checks:

  1. count takes the value h - 1 for exactly h values of n and the value h for the other p - h;
  2. m_2/p = u and m_4/p = u(1 - 3u);
  3. with V_k = m_k / (p ((p-1)/p)^k) for h >= 1 (the relation of Lemma 9.1):
     V_4 - 3 V_2^2 = (1 - 1/p)^(-4) u (1 - 6u);
  4. |(1 - 1/p)^(-4) u (1 - 6u)| <= 2, and where the value 2 is attained;
  5. m_k(p; h + p) = m_k(p; h) for k = 2, 4;
  6. at h = 0: m_2 = m_4 = 0.

This is a numerical companion to the comment on Remark 10.3 in `FourthMomentZ/Remarks.lean`; the
statements themselves are proved there for every prime. The script reads no file. It prints the
number of pairs (p, h), the number of pairs at which a check fails, and the pairs at which the
value 2 is attained; its exit code is 0 if no check fails.
"""
from fractions import Fraction
from math import gcd


def count(p, h, n):
    return sum(1 for m in range(1, h + 1) if gcd(m + n, p) == 1)


def moment(k, p, h):
    mean = Fraction(p - 1, p) * h
    return sum((count(p, h, n) - mean) ** k for n in range(1, p + 1))


def main():
    primes = [p for p in range(2, 60) if all(p % d for d in range(2, p))]
    cases = fails = 0
    extreme = []
    for p in primes:
        for h in range(p):
            cases += 1
            u = Fraction(h, p) * (1 - Fraction(h, p))
            values = [count(p, h, n) for n in range(1, p + 1)]
            ok = values.count(h - 1) == h and values.count(h) == p - h if h else values == [0] * p
            m2, m4 = moment(2, p, h), moment(4, p, h)
            ok = ok and m2 / p == u and m4 / p == u * (1 - 3 * u)
            w = (1 - Fraction(1, p)) ** (-4) * u * (1 - 6 * u)
            if h >= 1:
                v2 = m2 / (p * Fraction(p - 1, p) ** 2)
                v4 = m4 / (p * Fraction(p - 1, p) ** 4)
                ok = ok and v4 - 3 * v2 ** 2 == w
            else:
                ok = ok and m2 == 0 and m4 == 0
            ok = ok and abs(w) <= 2
            if abs(w) == 2:
                extreme.append((p, h, w))
            ok = ok and moment(2, p, h + p) == m2 and moment(4, p, h + p) == m4
            fails += not ok
    print('primes below 60: %d; pairs (p, h) with 0 <= h < p: %d' % (len(primes), cases))
    print('pairs where one of the six checks fails: %d' % fails)
    print('pairs where |(1 - 1/p)^(-4) u (1 - 6u)| = 2: %s'
          % ', '.join('p = %d, h = %d, value %s' % e for e in extreme))
    return 1 if fails else 0


if __name__ == '__main__':
    raise SystemExit(main())
