"""Exact finite table helper for SEPARATED-GATES.md. Standard library only.

Assumptions on the model, not checked here: independent finite input
experiments; selection once by total row mass; query the conditional
independent answers at the same selected record. A failed test excludes
universal finite-moment closure at *every* fixed full-support prior tuple,
not closure along a restricted family of posterior laws.
"""
from fractions import Fraction as Q
from itertools import product


def gate(sizes, K):
    # K maps each input tuple to its complete vector of output masses.
    S = tuple(range(len(sizes)))
    rows = list(product(*(range(n) for n in sizes)))
    if not rows or set(K) != set(rows):
        raise ValueError("need the entire Cartesian table")
    n = len(K[rows[0]])
    if not n or any(len(K[x]) != n for x in rows):
        raise ValueError("need a common nonempty output alphabet")
    if any(not isinstance(v, (int, Q, str)) for x in rows for v in K[x]):
        raise TypeError("use exact integers, Fraction, or rational strings")
    K = {x: tuple(map(Q, K[x])) for x in rows}
    s = {x: sum(K[x]) for x in rows}
    if not any(s.values()) or any(min(y) < 0 for y in K.values()):
        raise ValueError("need a nonzero nonnegative table")

    marks = {}
    for x in rows:                       # include zero rows
        for j in S:
            y = x[:j] + (0,) + x[j+1:]
            if s[x] != s[y]:
                marks[j] = (x, y)
    first = {}
    for x in rows:
        if not s[x]:
            continue
        key = tuple(x[j] for j in S if j not in marks)
        y = first.setdefault(key, x)
        for b in range(n):
            if K[x][b]*s[y] != K[y][b]*s[x]:
                return {"pass": False, "marks": marks, "conflict": (x, y, b)}
    F = {key: tuple(t/s[x] for t in K[x]) for key, x in first.items()}
    return {"pass": True, "marks": marks, "s": s, "F": F}


if __name__ == "__main__":
    X = list(product(range(2), repeat=2))
    equality = {x: (int(x == (0, 0)), int(x == (1, 1))) for x in X}
    paid_bit = {x: (int(x == (1, 0)), int(x == (1, 1))) for x in X}
    bad, good = gate([2, 2], equality), gate([2, 2], paid_bit)
    assert not bad["pass"] and bad["conflict"] == ((1, 1), (0, 0), 0)
    assert good["pass"] and set(good["marks"]) == {0}
    assert good["F"] == {(0,): (1, 0), (1,): (0, 1)}

    left = {Q(0): Q(1, 8), Q(1, 2): Q(3, 4), Q(1): Q(1, 8)}
    right = {Q(1, 4): Q(1, 2), Q(3, 4): Q(1, 2)}

    def moment(P, k):
        return sum(p*x**k for x, p in P.items())

    def two_ones(P, R):
        fee = num = 0
        for x, p in P.items():
            for y, t in R.items():
                s = (1-x)*(1-y) + x*y
                fee += p*t*s
                if s:
                    num += p*t*(x*y)**2/s
        return fee, num/fee

    assert all(moment(left, k) == moment(right, k) for k in range(4))
    assert two_ones(left, right) == (Q(1, 2), Q(23, 64))
    assert two_ones(right, right) == (Q(1, 2), Q(7, 20))
    print("PASS: row certificates and agree-or-reject probabilities")
