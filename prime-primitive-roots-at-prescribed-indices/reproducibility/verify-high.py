"""Independent high-range candidate generation via next-prime search."""
from math import isqrt
from sympy import isprime
from pathlib import Path
PS=[n for n in range(2,10000) if all(n%d for d in range(2,isqrt(n)+1))]
S=2**32
def factors(k):
    out=set()
    for d in range(2,isqrt(k)+1):
        if d*d>k: break
        while k%d==0:
            out.add(d)
            k//=d
    if k!=1: out.add(k)
    return out
def scan(a):
    low=1<<a
    cap=6*low
    B=isqrt(100*low-1)//(21*a)
    def score(L):
        return sum((B-512)*((S+p-1)//p)+256*S for p in L[4:])
    def upper(x,L,i):
        while i<len(PS) and x*PS[i]<cap:
            x*=PS[i]
            L=L+[PS[i]]
            i+=1
        if i>=len(PS): raise RuntimeError('insufficient prime table')
        return score(L)
    target=(B-256)*S
    cut=target-upper(1,[],0)
    found={}
    def gen(x,L,i):
        if score(L)>=cut or cap//x<=200:
            for k in range((low+x-2)//x,(cap-2)//x+1):
                p=k*x+1
                if p in found or not isprime(p): continue
                fac=sorted(set(L)|factors(k))
                v=score(fac)
                if v>=cut: found[p]=(v,fac)
            return
        for j in range(i,len(PS)):
            if upper(x,L,j)<cut: return
            gen(x*PS[j],L+[PS[j]],j+1)
        raise RuntimeError('insufficient prime table')
    gen(2,[2],1)
    lines=[f'{a} {target} {len(found)}']
    for n,(v,l) in sorted(found.items()):
        lines.append(f'{n} {v} {len(l)} '+' '.join(map(str,l)))
    Path(f'high-independent-{a}.txt').write_text('\n'.join(lines)+'\n')
    print(a,B,len(found),flush=True)
if __name__=='__main__':
    for a in (41,40,39):scan(a)
