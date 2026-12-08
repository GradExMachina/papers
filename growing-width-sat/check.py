"""Finite check of the reconstruction in Counting CNF models at growing clause width.

Run with Python 3.8+ and assertions enabled. We supply two rank-one corrections
and one block of cuts. We test every assignment, keeping full coefficient
tables at this small size. This skips sparsification, choosing checks, matrix
construction, the scalar grid, and the space-saving recursive summation.
"""

from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod


# Count (x0 OR x1) AND (NOT x0 OR x2). The failures f and g are exclusive.
# Give their bits five and three copies in a single parity check. This leaves
# its truth unchanged but makes the degree-four truncation genuinely modular.
K, MOD = 4, 16  # three variables, one check
POINTS = range(1, 9)
PLACES = (4, 2, 6)
CHECK, CLAUSE = 0, 2


def score(place, i):
    # Eight times the paper's score at offset i-1 on the cycle of length 8.
    delta = (place - (i - 1)) % 8
    return min(delta, 8 - delta) - 2


def bad(center, j, i):
    return abs(score(center, i) - score(PLACES[j], i)) > 2


degree = max(sum(bad(c, j, i) for i in POINTS)
             for c in (CHECK, CLAUSE) for j in range(3))
H = K * 2 * degree // len(POINTS)  # two literal factors per clause
assert degree == H == 2


# Sparse monomials in (z, Y, y, u0, u1, u2). Truncate only the Taylor order.
ZERO = (0,) * 6


class Poly(dict):
    def __add__(self, other):
        out = self.copy()
        for key, value in poly(other).items():
            out[key] = out.get(key, 0) + value
        return Poly((k, v) for k, v in out.items() if v)

    __radd__ = __add__

    def __mul__(self, other):
        out = {}
        for a, va in self.items():
            for b, vb in poly(other).items():
                if a[0] + b[0] <= H:
                    key = tuple(x + y for x, y in zip(a, b))
                    out[key] = out.get(key, 0) + va * vb
        return Poly((k, v) for k, v in out.items() if v)

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + (-1) * other

    def __rsub__(self, other):
        return poly(other) - self


def poly(x):
    return x if isinstance(x, Poly) else Poly({ZERO: Q(x)})


z, Y, y, *u = (Poly({tuple(int(i == j) for i in range(6)): Q(1)}) for j in range(6))


def lift(s):
    # One check, so the marker cap is simply the highest binomial index.
    value, choose = poly(1), poly(1)
    for j in range(1, K + 1):
        choose = choose * (s + (1 - j)) * Q(1, j)
        value += choose * Q((-2)**j, 2)
    return value


def jet(x, i, drop_remote=False):
    def read(center, j):
        d = prod((1 + (i + z) * Q(-1, p) for p in POINTS if bad(center, j, p)),
                 start=poly(1))
        c = d.get(ZERO, 0)
        if bad(center, j, i):
            assert c == 0
            return poly(0) if drop_remote else d * u[j]
        return c * x[j] + (d - c) * u[j]

    def copies(center):
        a, b, c = (read(center, j) for j in range(3))
        # The first literal matrix has a rank-one term with both rows
        # reading x1. Subtract that local read and restore it formally by y.
        return (1 - a - b + y) * (1 - b), (a - b + y) * (1 - c)

    f, g = copies(CHECK)
    local = lift(2*f + g + Y)
    f, g = copies(CLAUSE)
    source = 3*f + 2*g  # second rank correction, substituted for Y

    # Pair Y^m with [D^m] exp(D source), then y^b with [E^b] exp(E x1).
    # Read each exponential coefficient directly and restore both factorials.
    total = [Q(0)] * (H + 1)
    exp_m = poly(1)
    for m in range(K + 1):
        part = Poly({(j, 0, b, *alpha): val
                     for (j, power, b, *alpha), val in local.items() if power == m})
        for (j, _, b, *alpha), val in (part * exp_m).items():
            assert sum(alpha) <= j and b <= 2*K
            exp_b = Q(x[1]**b, factorial(b))
            owned = prod(bit**p for bit, p in zip(x, alpha))
            total[j] += factorial(m) * factorial(b) * val * exp_b * owned
        exp_m = exp_m * source * Q(1, m + 1)
    return total


def recover(jets):
    # Hermite value at T=0. For each i, divide its jet by the product B
    # of the other points' vanishing factors, as a series at T=i. Multiply
    # the truncated quotient back by B. This piece is zero at all other
    # points through order H and agrees with the jet at i.
    answer = Q(0)
    for i, jet_i in jets.items():
        others = [p for p in POINTS if p != i] * (H + 1)
        B = prod(i - p + z for p in others)
        coeff = [B.get((j,) + ZERO[1:], 0) for j in range(H + 1)]
        quotient = []
        for j, value in enumerate(jet_i):
            rest = sum(coeff[j-r] * q for r, q in enumerate(quotient))
            quotient.append((value - rest) / coeff[0])
        at_zero = sum(q * (-i)**j for j, q in enumerate(quotient))
        answer += prod(-p for p in others) * at_zero
    return answer


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions to run this check")
    # Check the Hermite rule on a basis through the full interpolation degree.
    for d in range(len(POINTS) * (H + 1)):
        jets = {i: [Q(comb(d, j) * i**(d-j)) if j <= d else Q(0)
                    for j in range(H + 1)] for i in POINTS}
        assert recover(jets) == int(d == 0)
    recovered = direct = 0
    needs_remote = needs_modulus = False
    for x in product((0, 1), repeat=3):
        a, b, c = x
        model = (a or b) and ((1 - a) or c)
        s = 5 * (1-a) * (1-b) + 3 * a * (1-c)
        expected = 1 + sum((-2)**j * comb(s, j) // 2 for j in range(1, K + 1))
        value = recover({i: jet(x, i) for i in POINTS})
        assert value == expected and value % MOD == model
        wrong = recover({i: jet(x, i, drop_remote=True) for i in POINTS})
        needs_remote |= wrong != expected
        needs_modulus |= value != model
        recovered += value
        direct += model
    assert needs_remote and needs_modulus
    assert recovered % MOD == direct == 4
    print("All 8 assignments agree. Removing remote Taylor terms changes recovery.")
    print(f"Lifted sum {recovered} modulo {MOD} gives {direct} models.")


if __name__ == "__main__":
    main()
