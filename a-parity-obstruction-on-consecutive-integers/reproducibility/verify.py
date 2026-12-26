"""Verify both certificates for the consecutive-support example, using integers."""
from collections import Counter
from itertools import combinations_with_replacement

P = (1, 4, 1, 1, 1, 3, 1, 1, 1, 1, 1, 2)
F = (-1, -2, 0, 2, 1, 0, 1, 1, 1, 2, 1, 0)
W = {
    (0, 4, 11): 1,
    (1, 3, 11): 2,
    (2, 2, 11): 1,
    (0, 5, 10): 1,
    (1, 4, 10): 1,
    (1, 5, 9): 2,
    (1, 6, 8): 2,
    (1, 7, 7): 1,
    (5, 5, 5): 1,
}


def main():
    assert all(v > 0 for v in P)
    assert sum(P) == 18 and sum(i * v for i, v in enumerate(P)) == 90
    assert sum(a * b for a, b in zip(P, F)) == 0
    assert sum(W.values()) == 12
    used = Counter()
    for block, copies in W.items():
        assert sum(block) == 15
        for v in block:
            used[v] += copies
    assert used == {i: 2 * c for i, c in enumerate(P)}

    blocks = [t for t in combinations_with_replacement(range(12), 3)
              if sum(t) == 15]
    score = {t: sum(F[v] for v in t) for t in blocks}
    assert len(score) == 21 and min(score.values()) == 0
    tight = {t for t, s in score.items() if s == 0}
    assert tight == set(W)
    assert all(t.count(2) % 2 == 0 for t in tight)
    assert P[2] == 1
    print("The 12 witness triples have profile 2p.")
    print("Of 21 admissible triples, 9 have score zero.")
    print("Every such triple has an even count of 2.")


if __name__ == "__main__":
    main()
