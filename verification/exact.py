"""Exact corroboration for a three-state unary PFA. No floating point."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product

if not __debug__:
    raise SystemExit('Run exact.py without -O and without PYTHONOPTIMIZE.')
half = F(1, 2)
quarter = F(1, 4)
T = ((half, 0, half), (0, quarter, 3 * quarter), (0, 0, 1))
start = (half, half, 0)
out = (1, 1, 0)
for row in (*T, start):
    assert all(p >= 0 for p in row) and sum(row) == 1


def run(bound):
    state = start
    for k in range(bound + 1):
        assert min(state) >= 0 and sum(state) == 1
        accepted = sum(x * y for x, y in zip(state, out))
        assert accepted == (half**k + quarter**k) / 2
        yield accepted
        state = tuple(sum(x * y for x, y in zip(state, col)) for col in zip(*T))


L = list(run(520))
print("PFA: exact forward state propagation through length 520.")


@lru_cache(None)
def atom(k):
    return half**k, quarter**k


def moment(dist):
    return tuple(sum(p * atom(i)[j] for p, i in dist) for j in range(2))


def check(dist, offsets):
    assert min(p for p, _ in dist) >= 0 and sum(p for p, _ in dist) == 1
    u, v = moment(dist)
    assert v - u**2 == sum(p * (atom(i)[0] - u)**2 for p, i in dist)
    assert (u**2 == v) == (len({i for p, i in dist if p}) == 1)
    for h in offsets:
        # h = length of the left and right contexts combined.
        assert sum(p * L[i + h] for p, i in dist) == (half**h*u + quarter**h*v)/2
    x, y = [sum(p * L[i + h] for p, i in dist) for h in (0, 1)]
    assert (u, v) == (8*y - 2*x, 4*x - 8*y)
    return (u, v)


def blend(p, x, y):
    if p == 0:
        return y
    if p == 1 or x == y:
        return x
    return None


def add(n, x, y):
    return (x + y) % n if x is not None and y is not None else None


def signature(dist, n=None):
    support = {k if n is None else k % n for p, k in dist if p}
    return next(iter(support)) if len(support) == 1 else None


def flat_laws(n):
    # All carrier elements; endpoints and a selection of proper weights.
    X = [None] + list(range(n))
    W = (F(0), F(1, 3), half, F(2, 3), F(1))
    for x in X:
        assert add(n, 0, x) == x == add(n, x, 0)
    for x, y, z in product(X, repeat=3):
        assert add(n, add(n, x, y), z) == add(n, x, add(n, y, z))
        for p in W:
            assert blend(p, x, x) == x and blend(F(0), x, y) == y
            assert blend(p, x, y) == blend(1-p, y, x)
            assert add(n, x, blend(p, y, z)) == blend(p, add(n, x, y), add(n, x, z))
            assert add(n, blend(p, x, y), z) == blend(p, add(n, x, z), add(n, y, z))
            for q in W:
                r = p + (1-p)*q
                for s in [p/r] if r else W:
                    assert r*s == p
                    assert blend(p, x, blend(q, y, z)) == blend(r, blend(s, x, y), z)
    # Noncancellation is deliberate, not a property of the syntactic model.
    assert blend(half, 0, 1) == blend(half, 0, None)


for n in range(2, 8):
    flat_laws(n)
print("Flat cyclic tests: all elements for moduli 2..7; five initial weights.")


seen = {}
count = 0
for w in combinations_with_replacement(range(5), 15):
    count += 1
    d = [(F(w.count(i), 15), i) for i in range(5)]
    m = check(d, (0, 1, 2, 7))
    sig = signature(d)
    if m in seen:
        assert seen[m] == sig
    seen[m] = sig
    for n in (5, 6, 9):
        assert signature(d, n) == sig
assert count == 3876 and len(seen) < count
print(f"Fifteen equal draws from lengths 0..4: {count} multisets, {len(seen)} moment pairs.")


for n in range(2, 513):
    q = half**n
    a = q*(1-2*q) / (2*(1-q*q))
    b = q*(2-q) / (1-q*q)
    assert 0 < a < 1 and 0 < b < 1
    left = [(a, 0), (1-a, n)]
    right = [(b, 1), (1-b, n+1)]
    assert check(left, (0, 1, 4, 7)) == check(right, (0, 1, 4, 7))
    assert signature(left) is None and signature(right) is None
    assert signature(left, n) == 0 and signature(right, n) == 1
    assert signature(left, n+2) is None and signature(right, n+2) is None
    if n == 2:
        assert (a, b) == (F(1, 15), F(7, 15))
        # Negative control: a missing factor of two must be caught.
        assert moment([(2*a, 0), (1-2*a, n)]) != moment(right)
        print(f"First crossing n=2: weights {a}, {b}, distinct residues 0, 1.")
print("PASS: 511 exact crossing identities and failures, moduli 2..512.")
