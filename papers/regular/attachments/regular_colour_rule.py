"""Exact arithmetic for the regular-colourability sign rule.

The theorem is for sufficiently large FIXED k or d. No effective cutoff is
asserted. Printing the proposed rule at a small input does not prove the
corresponding random-graph claim. No logarithms or floating-point tests.
"""
from math import comb
from sys import argv


def candidate(k):
    """ceil(2 log(m)/log(m^2/(m^2-m+1)) + 1/2)."""
    if k < 3:
        raise ValueError("need k>=3")
    m = k - 1
    R = m*m - m + 1

    def crossed(a):
        return m**(4*a-6) > R**(2*a-1)

    lo, hi = 2, 4
    while not crossed(hi):
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if crossed(mid):
            hi = mid
        else:
            lo = mid
    return hi


def sign_certificate(k):
    """Return (candidate, sign, left_numerator, right_numerator, denominator).

    A sign is the sign of Z_d^2 - (1-k*p^2)^d for the fixed point
    bracketed by the reported endpoints. A negative sign excludes k colours
    by the published ACG upper bound; a positive sign uses the new lower
    argument for sufficiently large k. No test of the cutoff is performed.
    """
    m = k - 1
    d = candidate(k)

    def evaluate(a, b):
        # alpha=a/b, p=(b-a)/(kb). Z_t is scaled by (kb)^t.
        D, t = k*b, b-a
        Z = Y = W = 0
        for i in range(1, k+1):
            r = D-i*t
            v = (-1)**(i+1)*comb(k, i)*r**(d-1)
            Z += v
            Y += (1-i)*v
            W += r*v
        return b*Y-a*Z, W*W, (D*D-k*t*t)**d

    l, u, b = 2, 3, 5*m
    while True:
        fl, zl, ql = evaluate(l, b)
        fu, zu, qu = evaluate(u, b)
        if fl < 0 or fu > 0:
            raise ValueError("no certified bracket in [2/(5m),3/(5m)]")
        if zl > qu:
            return d, 1, l, u, b
        if zu < ql:
            return d, -1, l, u, b
        j = l+u
        l, u, b = 2*l, 2*u, 2*b
        fj, _, _ = evaluate(j, b)
        if fj > 0:
            l = j
        elif fj < 0:
            u = j
        else:
            l = u = j


def chromatic_rule(d):
    """The proposed whp chromatic number at sufficiently large fixed d."""
    if d < 3:
        raise ValueError("need d>=3")
    lo, hi = 2, 3
    while candidate(hi) < d:
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if candidate(mid) >= d:
            hi = mid
        else:
            lo = mid
    if candidate(hi) > d:
        return hi
    return hi + int(sign_certificate(hi)[1] < 0)


if __name__ == "__main__":
    print("Arithmetic only; no effective large-k or large-d cutoff.")
    if len(argv) > 1 and argv[1] == "--degree":
        for item in argv[2:]:
            print("d", item, "chi-rule", chromatic_rule(int(item)))
    else:
        for k in (map(int, argv[1:]) if len(argv)>1 else (20, 21, 38, 53, 63, 97)):
            d, sig, l, u, b = sign_certificate(k)
            print("k", k, "a", d, "sign", sig, "alpha", f"[{l},{u}]/{b}")
