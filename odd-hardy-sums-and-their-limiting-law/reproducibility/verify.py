"""Check the marked-word and opposite-order identities for the odd theta sum.

All arithmetic is integral. Each route is computed independently. Running
this script tests finite ranges only.
"""
from collections import Counter
from math import gcd
import argparse


def direct(n):
    return sum(1 - 2 * ((j + 1 + h * j // n) & 1)
               for h in range(1 + (n & 1), n, 2)
               for j in range(1, n))


def even_word(h, n):
    while h:
        if h < 0:
            flip = -1
            h = -h
        else:
            flip = 1
        a = 2 * ((n + h) // (2*h))
        yield flip*a
        h, n = flip * (a*h - n), h


def cf(n):
    return sum(1 if a > 0 else -1
               for h in range(1 + (n & 1), n, 2) for a in even_word(h,n))


def orientation(u, v):
    assert 0 < u < v and u % 2 and v % 2 and gcd(u, v) == 1
    return 1 if 2 * pow(u, -1, v) < v else -1


def cases(n):
    # Each tuple has 2n = u*i + v*j. Enumerate via the two odd summands.
    divisors = [[] for _ in range(2*n)]
    for d in range(1, 2*n, 2):
        for m in range(d, 2*n, 2*d):
            divisors[m].append(d)
    for m in range(1, 2*n, 2):
        for u in divisors[m]:
            for v in divisors[2*n-m]:
                if u < v and gcd(u,v) == 1:
                    yield u,v,m//u,(2*n-m)//v


def one_factor(m):
    return m-2+2*sum((m-1)//r-1 for r in range(3,m,2)
                      if gcd(m,r)==1 and pow(m,-1,r)%2)


def explicit(n):
    total = 0
    for x in range(1,n,2):
        g = gcd(x,n)
        if g == x:
            total += n//x - 1
        elif pow(n//g,-1,x//g)%2:
            total += 2*(n//x) - 1
    return total


def check(n):
    lhs = direct(n)
    assert cf(n) == lhs, n
    terms = set(cases(n))
    weighted = Counter()
    pairs = Counter()
    unit = 0
    bplus = bminus = adjacent = 0
    mapped = set()
    for u,v,i,j in terms:
        s = orientation(u,v)
        if v == u+2:
            assert s == 1
            adjacent += 1
        if i == j:
            if s == 1:
                bplus += 1
            else:
                bminus += 1
            weighted['tie'] += s
        else:
            k,r = divmod(min(i,j),abs(i-j))
            m = k*(u+v) + (u if i > j else v)
            t = (m,m+u+v,abs(i-j)-r,r)
            assert t in terms and t not in mapped
            assert orientation(*t[:2]) == (s if i > j else -s)
            mapped.add(t)
            if i < j:
                weighted['low'] += s
            else:
                weighted['high'] += s
                g = gcd(i,j)
                mate = (j//g,i//g,g*v,g*u)
                assert mate in terms
                a = orientation(*mate[:2])
                pairs[s,a] += 1
                if min(u,j//g) == 1:
                    assert (s,a) != (-1,-1)
                    if (s,a) == (1,1):
                        unit += 1
    assert mapped == {t for t in terms if t[1] != t[0]+2}
    assert adjacent == bplus + bminus == n//2
    assert weighted['low'] == bminus
    assert weighted['low'] + weighted['tie'] == bplus
    assert pairs[1,-1] == pairs[-1,1]
    assert lhs == sum(weighted.values())
    assert lhs == bplus + pairs[1,1] - pairs[-1,-1]
    assert unit == sum(one_factor(n//g) for g in range(1,n,2) if n%g==0)
    assert bplus+unit == explicit(n)
    return lhs,bplus,unit,pairs[1,1]-unit,pairs[-1,-1]


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('limit', type=int, nargs='?', default=300)
    args = parser.parse_args()
    print('n A B+ unit core++ core--')
    for n in range(2,args.limit+1):
        row = check(n)
        if n in (2,3,5,9,17,41,95,179,233,314,557,997,args.limit):
            print(n,*row)
    print('Identities and bijections checked for 2 <= n <=',args.limit)
