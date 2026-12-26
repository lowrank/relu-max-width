"""Exact check of the star identity for max_4 (notes/superlinear.md, section 16.3):

    4 max(x_0..x_3) - (x_0+x_1+x_2+x_3)
        = 2/3 * sum_{e != c} relu( sum_{a not in {e,c}} relu(x_a - x_e) - relu(x_c - x_e) )
          - 1/3 * sum_{matchings ab|cd} |x_a + x_b - x_c - x_d| .

There are 12 star neurons, one for each ordered pair (e, c). Both sides are continuous,
positively homogeneous, translation invariant and linear on every cell of the arrangement of
all their kink hyperplanes. So they agree everywhere iff they agree on every ray of that
arrangement. In the 3-dimensional quotient R^4/R1, a ray is the intersection of two kink
hyperplanes. The script lists every kink hyperplane, checks every such ray in both
directions in exact arithmetic, and prints PASS.
"""
import itertools
from fractions import Fraction

N = 4
relu = lambda t: t if t > 0 else 0


def lhs(x):
    return 4 * max(x) - sum(x)


def rhs(x):
    s = Fraction(0)
    for e in range(N):
        for c in range(N):
            if c == e:
                continue
            g = sum(relu(x[a] - x[e]) for a in range(N) if a not in (e, c)) - relu(x[c] - x[e])
            s += Fraction(2, 3) * relu(g)
    for (a, b), (c, d) in [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]:
        s -= Fraction(1, 3) * abs(x[a] + x[b] - x[c] - x[d])
    return s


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
    for e in range(N):
        for c in range(N):
            if c == e:
                continue
            inner = []
            for a in range(N):
                if a == e:
                    continue
                w = [0] * N
                w[a] += 1
                w[e] -= 1
                inner.append((1 if a != c else -1, w))
            # inner kinks and every possible zero-set piece of the outer relu (subset sums)
            for r in range(1, len(inner) + 1):
                for sub in itertools.combinations(inner, r):
                    w = [sum(co * v[i] for co, v in sub) for i in range(N)]
                    if any(w):
                        H.add(canon(w))
    for (a, b), (c, d) in [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]:
        w = [0] * N
        w[a] = w[b] = 1
        w[c] = w[d] = -1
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
    print(f"max_4 star identity: {len(H)} kink hyperplanes, {checked} rays checked: PASS")


if __name__ == "__main__":
    main()
