"""Independent check in exact arithmetic. Uses only the Python standard library.

examples.py [number of random cases for each horizon up to three]
"""
from fractions import Fraction as F
from functools import lru_cache
import random
import sys


def delta(a, b, c, d, n):
    """Advantage of pulling Beta(c, d) first against Beta(a, b), n pulls in total."""
    @lru_cache(None)
    def forced(i, j, k, l):
        m = n - i - j - k - l
        if m == 0:
            return F(0), F(0)
        best = lambda *s: max(forced(*s))
        x, y = (a + i) / (a + b + i + j), (c + k) / (c + d + k + l)
        return (x * (1 + best(i + 1, j, k, l)) + (1 - x) * best(i, j + 1, k, l),
                y * (1 + best(i, j, k + 1, l)) + (1 - y) * best(i, j, k, l + 1))
    left, right = forced(0, 0, 0, 0)
    return right - left


def family(n):
    """The explicit priors used for n >= 4 pulls."""
    m = n - 3
    d = F(3 * m + 4, 2)
    c = m * (d + F(15, 16))
    b = m / (32 * (n - 1) * (c + d))
    return c * b / ((n - 1) * (d + 1)), b, c, d


print("Explicit family. The right machine gets s more successes and f more failures.")
for n in range(4, 9):
    a, b, c, d = family(n)
    old = delta(a, b, c, d, n)
    k = 1
    while True:
        s, f = 16 * c * k, 16 * d * k
        assert s.denominator == f.denominator == 1
        new = delta(a, b, c + s, d + f, n)
        less = delta(a, b, c + s, d + f + 1, n)
        assert new < 0 and less < 0
        if old < new and old < less:
            break
        k *= 2
    print(f"n={n} s={s} f={f} advantage {float(old):.9e} rises to {float(new):.9e}, "
          f"with one more failure to {float(less):.9e}")

print("Examples with small numbers.")
x = delta(F(1, 10), F(4, 15), F(289, 66), F(272, 66), 4)
y = delta(F(1, 10), F(4, 15), F(51, 11), F(48, 11), 4)
assert (x, y) == (-F(6224, 73616279), -F(848, 58118115)) and x < y < 0
print("n=4 ", x, "rises to", y)
for a, b in ((F(5, 64), F(15, 64)), (F(13, 169), F(38, 169))):
    x, y = (delta(a, b, a + r, b + 3 * r, 16) for r in (8, 9))
    assert x < y < 0
    print(f"n=16 common prior Beta({a}, {b}), record 8 of 32 to 9 of 36: {float(x):.12f} rises to {float(y):.12f}")
for a, b, c, d, s, t in ((F(6, 29), F(11, 29), F(10, 29), F(19, 29), 38, 39),
                         (F(45, 208), F(85, 208), F(9, 26), F(17, 26), 42, 43)):
    x, y = (delta(a, b, c * u, d * u, 13) for u in (s, t))
    assert x < y < 0
    print(f"n=13 Lemma S, concentration {s} to {t}: {float(x):.12f} rises to {float(y):.12f}")

cases = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
rng = random.Random(1972)
shape = lambda: F(rng.randint(1, 60), rng.choice((1, 2, 5, 12, 40, 100)))
for n in (1, 2, 3):
    used = 0
    for _ in range(cases):
        a, b, c, d = (shape() for _ in range(4))
        if rng.random() < .6:                      # near a tie the condition matters most
            b = a * d / c * F(rng.randint(80, 130), 100)
        i, j = shape(), F(0)
        j = i * d / c * F(rng.choice((100, 100, 105, 200)), 100)
        new = delta(a, b, c + i, d + j, n)
        if new <= 0:
            used += 1
            assert new <= delta(a, b, c, d, n), (a, b, c, d, i, j, n)
    print(f"n={n} random cases {cases}, condition satisfied in {used}, no violation")
