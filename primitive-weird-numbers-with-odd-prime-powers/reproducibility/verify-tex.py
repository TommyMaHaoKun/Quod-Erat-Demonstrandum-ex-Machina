"""Audit the actual printed LaTeX tables, independent of any data file."""
import math
import re
from pathlib import Path
from itertools import product
import sys

text = Path(sys.argv[1]).read_text("utf8")
big = dict((name, int(num)) for name,num in
           re.findall(r"^(z|p|q|r_1|r_0)&=(\d+)[,\.]",text,re.M))
P = {}
for i, a, row in re.findall(r"^(\d+) & (\d+) & \$(.*)\$ \\\\",text,re.M):
    factors = []
    i, a = int(i), int(a)
    assert i == len(P)+1
    for part in row.split(r"\cdot "):
        part = part.strip()
        if part.startswith("P_"):
            k = int(re.fullmatch(r"P_\{(\d+)\}",part)[1])
            factors.append(P[k])
        else:
            hit = re.fullmatch(r"(\d+)(\^\{(\d+)\})?",part)
            p, e = int(hit[1]), int(hit[3] or "1")
            assert 1 < p < 10**5 and all(p%d for d in range(2,math.isqrt(p)+1))
            factors.extend([p]*e)
    n = 1+math.prod(factors)
    assert pow(a,n-1,n) == 1
    for p in set(factors):
        assert pow(a,(n-1)//p,n) != 1
    P[i] = n
assert len(P) == 40
z,p,q,r = (P[k] for k in (30,34,38,40))
assert big == dict(z=z,p=p,q=q,r_1=r//10**57,r_0=r%10**57)
print("40 printed rows pass with their displayed witnesses")
print("All decimal factors match the theorem")
u = 36979
B = 2**13 * u * 41729 * 99689
ps = (2,u,41729,99689,z,p,q,r)
es = (13,1,1,1,1,3,1,1)
divs = [math.prod(t) for t in product(*([a**k for k in range(e+1)] for a,e in zip(ps,es)))]
assert len(divs)==len(set(divs))==3584
N = max(divs)
E = sum(divs)-2*N
m = B*z
L = u*p**3*q
W = u*z*p
S = sum(d for d in divs if B%d==0)
T = sum(d for d in divs if m%d==0)
A = [sum(d for d in divs if m*p**i%d==0) for i in range(4)]
V1 = A[3] + q*(A[2]+p*(A[1]+p*(T+p*16383)))
V2 = T + p*(S+16383*z)
assert W < min(q,p*p)
assert 1000*V1 < 464*L and 1000*V2 < 444*W
assert 950*L < 1000*E < 970*L and 999*L < 1000*r*W < 1001*L
assert E < min(N//r,N//p**3,p**3*r)
small = [d for d in divs if d<=E]
assert len(small) == 1932
assert 930*E < 1000*sum(small) < 931*E
assert sum(small) <= V1 + r*V2 < E
print("All displayed inequalities (1) and the truncation ratio pass")
assert 2*B-S==16 and 2*m-T==256
assert 16*(z-16)==S and 256*(p-64)==T
assert q%(2**30)==1 and r%(2**40)==1
assert 2*m*p**3-A[3]==256*(63*p**2+63*p+64)
print("Construction values hold for the expansion 63p^2+63p+64")
