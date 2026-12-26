"""Validate a 676-digit primitive weird number with an odd prime to exponent four.

Requires python-flint. All arithmetic is exact. FLINT's is_prime performs
a rigorous primality test.
"""
from math import gcd
from flint import fmpz

B0 = 8192 * 36979 * 41729 * 99689
S0 = 16383 * 36980 * 41730 * 99690
y = 157521680413797391
z = 1550817487524157389267302161965439
p = 37578669993917813432917774826581790747078775825522124123800416597
q = 4081376989918436521015495341392035110307882306544265217475717303103664144473596480740815986313184945102171677769767057613209589
r = 3716454605827601985949159560018484484240909733667617563460599762285050051924583089105988947225538628654573439630772365434769666483426152256310944058399131318676929384605595407987292823335642809695431058491868695316866524881

powers = {2:13, 36979:1, 41729:1, 99689:1, y:1, z:1, p:4, q:1, r:1}
divisors = [1]
for f, k in powers.items():
    if not fmpz(f).is_prime():
        raise ValueError(f"{f} is composite")
    divisors = [d * f**j for d in divisors for j in range(k+1)]
assert len(set(divisors)) == len(divisors) == 8960
B = B0*y
S = S0*(y+1)
U = 36979*y
F = S0 + 16383*y
m = B*z
T = S*(1+z)
A = T*(1+p+p**2+p**3+p**4)
N = m*p**4*q*r
E = A*(1+q)*(1+r)-2*N
L = U*p**3*q
W = U*z*p
V1 = A+q*(T*(1+p+p*p)+p*(T*(1+p)+p*(T+p*F)))
V2 = T+p*(S+z*F)
assert U < z < p < q < r
assert E < min(L,r*W) and W < min(q,p*p)
assert 1000*(V1+r*V2) < 924*E
a,b,c = N//r,N//p**4,p**4*r
assert min(a,b,c)>E and gcd(a,gcd(b,c)) == 1
assert max(divisors) == N
assert sum(divisors) == 2*N+E
small = [d for d in divisors if d <= E]
assert 0 < sum(small) <= V1 + r*V2 < E
for f in powers:
    d = N//f
    assert sum(x for x in divisors if d % x == 0) < 2*d
print("N =", N)
print("Digits =", len(str(N)))
print("Excess =", E)
print("Divisors =", len(divisors))
print("Small divisors =", len(small))
print("Excess minus the sum of small divisors =", E - sum(small))
print("The nine prime factors and both primitivity checks passed.")
