"""A finite illustration of Sections 4–5 with K=1 and delta=log(3/2)."""

from math import log, pi
import numpy as np
from scipy.special import gamma, iv

DELTA = log(1.5)
OMEGA = pi / DELTA
EPS = 0.4 * np.exp(-pi * OMEGA / 2)


def harmonics(n):
    k = np.arange(n + 1)
    s = 0.5 - 1j * OMEGA * k
    g = iv(k, EPS) / gamma(s)
    g[1:] *= 2  # combine conjugates
    return g, g / s


def profile(t, coefficients):
    w = np.exp(-1j * OMEGA * t)
    return np.polynomial.polynomial.polyval(w, coefficients).real


def mass(x, h):
    return np.sqrt(x) * profile(np.log(x), h)


def sample(blocks, seed, g, h):
    # Each consecutive pair is symmetric about its common midpoint in mass.
    u = np.random.default_rng(seed).random(blocks)
    v = np.arange(2 * blocks, dtype=float)
    v[::2] += u
    v[1::2] += 1 - u
    assert (np.abs(v[::2] + v[1::2] - (4 * np.arange(blocks) + 2)) < 1e-9).all()

    # D(y_j) = v_j. Newton's method uses D'(y) = g(log y)/sqrt(y).
    y = (v / h[0].real) ** 2
    for _ in range(7):
        y -= (mass(y, h) - v) * np.sqrt(y) / profile(np.log(y), g)
        assert y.min() > 0
    assert np.max(np.abs(mass(y, h) - v)) < 1e-8

    j = np.arange(y.size)
    a = j + np.maximum.accumulate(np.maximum(1, np.ceil(y).astype(np.int64) - j))
    assert a[0] >= 1 and (np.diff(a) > 0).all()
    return a


def pairs(a, p, q, x):
    assert p * int(a[-1]) > x and q > p
    counts = np.searchsorted(a, (x - p * a) // q, side="right")
    return int(counts.sum())


def main():
    g, h = harmonics(16)
    t = np.linspace(0, 2 * DELTA, 1025)
    # Compare two truncations and check the range over one period.
    for low, high in zip((g, h), harmonics(24)):
        assert np.max(np.abs(profile(t, low) - profile(t, high))) < 1e-12
    assert profile(t, g).min() > 0
    values = profile(t, h)
    print(f"Profile range on the grid: {values.min():.6f} to {values.max():.6f}")
    a = sample(12000, 156813, g, h)
    for p, q in [(2, 3), (8, 27)]:
        small = a[:100]
        brute = (p * small[:, None] + q * small[None, :] <= 5000).sum()
        assert pairs(small, p, q, 5000) == brute
        print(f"\n(p,q) = ({p},{q})")
        print("         x   A(x)/sqrt(x)    H(log x)    pairs     scaled error")
        for x in [10**k for k in range(4, 9)]:
            assert x < a[-1]
            count = pairs(a, p, q, x)
            ratio = np.searchsorted(a, x, side="right") / np.sqrt(x)
            error = (count - x / np.sqrt(p * q)) / (x**0.25 * np.sqrt(log(x)))
            print(f"{x:10d}   {ratio:12.6f}   {profile(log(x), h):9.6f}"
                  f"   {count:8d}   {error:12.5f}")


if __name__ == "__main__":
    main()
