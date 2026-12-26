"""Independent third check of the finite range of MO 332147.

Use trial division for the primes and Gauss's lemma as a floor-sum parity.
The order of the four patterns is (--), (-+), (+-), (++).
"""
from math import isqrt
from hashlib import sha256
from struct import pack

STOP = 2**20

def odd_primes(stop):
    primes = [3]
    for m in range(5,stop,2):
        for p in primes:
            if p*p > m:
                primes.append(m)
                break
            if m % p == 0:
                break
    return primes

def gauss(a,p):
    # The number of j=1,...,(p-1)/2 whose least residue aj mod p
    # exceeds p/2 has the parity of sum floor(2aj/p).
    # Include the zero term. Evaluate by exchanging the counting axes.
    h = (p+1)//2
    a = 2*(a%p)
    b = 0
    m = p
    parity = 0
    while True:
        z, a = divmod(a,m)
        if z & 1:
            parity ^= (h >> 1) & 1  # h(h-1)/2 mod 2
        z, b = divmod(b,m)
        parity ^= z & h & 1
        h, b = divmod(a*h+b,m)
        if h == 0:
            return 1-2*parity
        a, m = m, a

def check():
    primes = odd_primes(2*STOP)
    print('Odd primes', len(primes), primes[-1], flush=True)
    for p in primes:
        if p>300: break
        squares = {i*i%p for i in range(1,p)}
        for a in range(1,p):
            if (gauss(a,p)==1)!=(a in squares):
                raise ValueError(a,p)
    missing = [[] for _ in range(4)]
    idx = 0
    max_steps = (0,0)
    digest = sha256()
    for n in range(6,STOP):
        while primes[idx]<=n: idx += 1
        square = isqrt(2*n)**2 == 2*n
        left = 2 if square else 4
        k = idx
        out = [0]*4
        while left and k<len(primes) and primes[k]<2*n:
            p=primes[k]
            a=gauss(-n,p)
            b=gauss(2*n,p)
            if square and b==-1: raise ValueError('square',n,p)
            s=(a+1)+(b+1)//2
            if out[s]==0:
                out[s]=p
                left-=1
            k+=1
        for j,p in enumerate(out):
            if p==0 and (not square or j%2):missing[j].append(n)
        if n>6 and max(out[:2])==0: raise ValueError('negative sign missing',n)
        if max(out[1::2])==0: raise ValueError('positive sign missing',n)
        max_steps=max(max_steps,(k-idx,n))
        digest.update(pack('<5I',n,*out))
    print('Missing admissible patterns',missing)
    print('Largest scan and index',max_steps)
    print('SHA-256',digest.hexdigest())

if __name__=='__main__':
    check()
