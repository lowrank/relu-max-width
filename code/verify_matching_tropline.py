"""Exact check of a level-4 identity from notes/superlinear.md, section 16.5: braid stars
produce the "matching" tropical line, whose kinks are not star hyperplanes.

    max(0, m_A, m_B) = relu(relu(x1-x0) - relu(x2-x0) - relu(x3-x0))
                     + relu(relu(x3-x2) - relu(x1-x2) - relu(x0-x2))
                     - relu(relu(x0-x2) - relu(x1-x2) - relu(x3-x2))
                     - relu(relu(x1-x3) - relu(x0-x3) - relu(x2-x3))
                     - relu(x2-x3) + relu(x1-x2) + relu(x0-x1+x2-x3) + relu(x0-x2) + x2 - x3,

where m_A = x0+x1-x2-x3 and m_B = x0+x2-x1-x3. The four neurons are relu of braid stars
(centres 0, 2, 2, 3). Both sides are continuous, positively homogeneous, translation
invariant and linear on every cell of the arrangement of all their kink hyperplanes. So they
agree everywhere iff they agree on every ray of that arrangement; the script checks every ray
in both directions in exact arithmetic and prints PASS.
"""
import itertools
from fractions import Fraction

N = 4
relu = lambda t: t if t > 0 else 0

# (centre, positive members, negative members) of each braid star; sign of the neuron
NEURONS = [(+1, 0, [1], [2, 3]), (+1, 2, [3], [1, 0]), (-1, 2, [0], [1, 3]), (-1, 3, [1], [0, 2])]
R1H = [(-1, (0, 0, 1, -1)), (+1, (0, 1, -1, 0)), (+1, (1, -1, 1, -1)), (+1, (1, 0, -1, 0))]
LIN = (0, 0, 1, -1)


def lhs(x):
    return max(0, x[0] + x[1] - x[2] - x[3], x[0] + x[2] - x[1] - x[3])


def rhs(x):
    s = Fraction(0)
    for sg, e, pos, neg in NEURONS:
        s += sg * relu(sum(relu(x[c] - x[e]) for c in pos) - sum(relu(x[c] - x[e]) for c in neg))
    for co, w in R1H:
        s += co * relu(sum(wi * xi for wi, xi in zip(w, x)))
    return s + sum(li * xi for li, xi in zip(LIN, x))


def canon(w):
    from math import gcd
    g = 0
    for t in w:
        g = gcd(g, abs(t))
    w = tuple(t // g for t in w)
    first = next(t for t in w if t)
    return w if first > 0 else tuple(-t for t in w)


def kink_normals():
    H = set()
    for _, e, pos, neg in NEURONS:
        inner = []
        for c in pos + neg:
            w = [0] * N
            w[c] += 1
            w[e] -= 1
            inner.append((1 if c in pos else -1, w))
        for r in range(1, len(inner) + 1):
            for sub in itertools.combinations(inner, r):
                w = [sum(co * v[i] for co, v in sub) for i in range(N)]
                if any(w):
                    H.add(canon(w))
    for _, w in R1H:
        H.add(canon(w))
    for w in [(1, 1, -1, -1), (1, -1, 1, -1), (0, 1, -1, 0)]:   # kinks of the left side
        H.add(canon(w))
    return sorted(H)


def ray(w1, w2):
    """Generator of {x : <w1,x> = <w2,x> = 0, sum x = 0} (None if not a line), integer coords."""
    rows = [w1, w2, (1,) * N]
    def det3(cols):
        m = [[rows[i][j] for j in cols] for i in range(3)]
        return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
                - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
                + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))
    v = []
    for j in range(N):
        cols = [k for k in range(N) if k != j]
        v.append((-1) ** j * det3(cols))
    return v if any(v) else None


def main():
    H = kink_normals()
    checked = 0
    for w1, w2 in itertools.combinations(H, 2):
        r = ray(w1, w2)
        if r is None:
            continue
        for s in (1, -1):
            x = [Fraction(s * t) for t in r]
            if lhs(x) != rhs(x):
                print("FAIL at", x)
                raise SystemExit(1)
            checked += 1
    print(f"matching tropical line identity: {len(H)} kink hyperplanes, {checked} rays checked: PASS")


if __name__ == "__main__":
    main()
