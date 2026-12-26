"""Numerical checks of the identities in the limiting-law paper.

All loops are finite. This script uses the Python standard library only.
"""
from cmath import exp
from math import fsum, gcd, pi, tan


def tangent_sum(n, q):
    return fsum(tan(pi*((n*a) % q)/q) for a in range(1, (q+1)//2))


def square_sign(x, q):
    a = x % q
    return 0 if a == 0 else 1 if 2*a < q else -1


def by_inverse(u, v):
    return -fsum(square_sign(j*u, v)/tan(pi*j/(2*v))
                 for j in range(1,v,2))


def square_coefficient(h, v):
    if h == 0:
        return 0j
    angle = pi*h/(2*v)
    return -1j/(v*tan(angle)) if h % 2 else 1j*tan(angle)/v


def check_sign(v):
    for h in range(-(v//2), v//2+1):
        direct = sum(square_sign(a,v) * exp(-2j*pi*a*h/v)
                     for a in range(v))/v
        assert abs(direct-square_coefficient(h,v)) < 1e-11


def check_prime(p, m, z):
    # z is the fixed residue of U modulo m.
    g = gcd(m,z)
    l = m//g
    v = l*p
    alpha = g*pow(l,-1,p) % p
    beta = pow(2*(z//g)*p,-1,l) if l > 1 else 0
    extended = 0j
    for t in range(p):
        u = (l*alpha*t + p*beta) % v
        value = by_inverse(u,v)
        if t != 0:
            b = pow(2*t,-1,p)
            n = z + m*((b-z)*pow(m,-1,p) % p)
            assert u == pow(2*(n//g),-1,v)
            assert abs(value-tangent_sum(n,m*p)) < 1e-8
        extended += value*exp(-2j*pi*t/p)/p

    # Expand in the frequencies of the centered square wave on Z/vZ.
    zero_shift = 0j
    other_shifts = 0j
    for j in range(1,v,2):
        for h in range(-(v//2),v//2+1):
            if (g*h*j-l) % p:
                continue
            term = (-square_coefficient(h,v) * exp(2j*pi*h*j*beta/l)
                    / tan(pi*j/(2*v)))
            if g*h*j == l:
                zero_shift += term
            else:
                other_shifts += term
    assert abs(extended-zero_shift-other_shifts) < 1e-8
    if m == 1:
        assert abs(zero_shift-1j/(p*tan(pi/(2*p))**2)) < 1e-8
    return 1


if __name__ == '__main__':
    for v in range(3,130,2):
        check_sign(v)
    print("Square-wave Fourier coefficients checked for odd v from 3 to 129.")
    tests = 0
    for p in (5,7,11,13,17,19,23,29,31,37,41,43):
        for m in range(1,p//2+1,2):
            for z in range(m):
                tests += check_prime(p,m,z)
    print("Conditional Fourier identity checked for",tests,"triples (p,m,z).")
