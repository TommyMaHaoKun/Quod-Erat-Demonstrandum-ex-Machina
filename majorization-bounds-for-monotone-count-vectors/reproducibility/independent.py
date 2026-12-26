"""Cross-check via Ferrers layers and integer hinges."""
from functools import lru_cache


def layers(mass, floor=1):
    if mass == 0:
        yield ()
    for s in range(floor, mass + 1):
        if 0 < mass - s < s:
            continue
        for tail in layers(mass - s, s):
            yield (s,) + tail


def le(left, right):
    assert len(left) == len(right) and sum(left) == sum(right)
    for z in set(left + right):
        assert sum(max(v - z, 0) for v in left) <= sum(max(v - z, 0) for v in right)


@lru_cache(maxsize=50000)
def paired_sums(z):
    if not z:
        return {()}
    return {
        tuple(sorted((z[0]+z[j],) + y))
        for j in range(1, len(z))
        for y in paired_sums(z[1:j]+z[j+1:])
    }


def audit(limit):
    count = pairs = triples = 0
    for mass in range(2, limit + 1):
        for ell in layers(mass):
            moment = sum(s*(s-1)//2 for s in ell)
            for n in range(2, mass+1):
                m, bad = divmod(mass, n)
                if bad or moment % m:
                    continue
                c = moment//m
                if ell[-1] > c+1:
                    continue
                x = sorted(i for s in ell for i in range(s))
                for a in range(c//n + 1):
                    b = c - (n-1)*a
                    assert sum(a*(a+1) - max(0, a-s)*max(0, a-s+1)
                               for s in ell) >= sum(max(0, s-b)*(max(0, s-b-1)) for s in ell)
                high = [sum(x[i:i+n-1]) for i in range(0, mass-m, n-1)]
                target = [c-d for d in x[-m:]]
                low = [0]*m
                for j in range(n-1):
                    low.sort()
                    low = [v + x[(j+1)*m-1-i] for i, v in enumerate(low)]
                le(low, target)
                le(target, high)
                if n == 3 and m <= 7:
                    for sums in paired_sums(tuple(x[:-m])):
                        le(low, list(sums))
                        le(list(sums), high)
                        pairs += 1
                    triples += 1
                count += 1
    print('Ferrers profiles by order', count, 'pair vectors', pairs, 'triples profiles', triples)
    if limit == 36:
        assert count == 162662


if __name__ == '__main__':
    audit(36)
