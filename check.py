"""Independent checks for "Katrina's Staircase and Katrina's Necklace".

Plain Python 3, no packages. Run: python3 check.py   (a few seconds)
The proofs are in Staircase.lean and Necklace.lean. This script only counts.
"""
import itertools, random
from math import comb

def schroder(top):
    s = [1]
    for n in range(top):
        s.append(s[n] + sum(s[k] * s[n - k] for k in range(n + 1)))
    return s

S = schroder(30)

def walk_counts(gold, most):
    """Walks from 0 to 0 with 1, 2, ..., most climbs. gold(h) says whether height h is gold."""
    top = 2 * most + 4
    ways, out = [1] * (top + 3), []
    for c in range(1, most + 1):
        new, run = [], 0
        for h in range(top - 2 * c + 2):
            run += ways[h + (1 if gold[h] else 2)]
            new.append(run)
        ways = new
        out.append(ways[0])
    return out

def prediction(g):
    """Theorem 2: (number of climbs, count) for the first wrong count, or None if g obeys the rule so far."""
    if not g[0]:
        return 2, S[1] + 1
    z = a = b = 0
    while True:
        if z + 1 >= len(g): return None
        if g[z + 1]: return a + 2 * b + 3, S[a + 2 * b + 2] - 2 ** b
        if z + 2 >= len(g): return None
        if g[z + 2]: a, z = a + 1, z + 2; continue
        if z + 3 >= len(g): return None
        if g[z + 3]: b, z = b + 1, z + 3; continue
        return a + 2 * b + 4, S[a + 2 * b + 3] + 2 ** b

def staircase():
    rng, broken, fail = random.Random(1), 0, 0
    for bits in range(2 ** 15):
        g = [bool(bits >> h & 1) for h in range(15)]
        want = prediction(g)
        if want is None: continue
        broken += 1
        m, value = want
        above = [rng.random() < .5 for _ in range(2 * m + 6)]          # any colors above height 14
        got = walk_counts(g + above, m)
        fail += got[:-1] != S[:m - 1] or got[-1] != value
    print(f"staircase: {broken} of 32768 paintings of heights 0-14 break the rule; wrong predictions: {fail}")
    assert fail == 0

    # paintings that obey the rule: every pattern of seven gaps, split by the number of climbs of two
    bad, most = 0, 10
    for gaps in itertools.product((2, 3), repeat=7):
        g = [True]
        for s in gaps: g += [False] * (s - 1) + [True]
        g += [False, True] * (most + 8)
        ways = [{0: 1} for _ in range(len(g))]
        for c in range(1, most + 1):
            new, run = [], {}
            for h in range(len(g) - 2 * c - 2):
                run = dict(run)
                for k, v in ways[h + (1 if g[h] else 2)].items():
                    k += not g[h]
                    run[k] = run.get(k, 0) + v
                new.append(run)
            ways, n = new, c - 1
            bad += sum(ways[0].values()) != S[n]
            bad += any(ways[0].get(k, 0) != comb(n + k, 2 * k) * comb(2 * k, k) // (k + 1) for k in range(n + 1))
    print(f"staircase: 128 gap patterns through {most} climbs; mismatches with S(n) or C(n+k,2k)Cat(k): {bad}")
    assert bad == 0

def least_turn(w):
    n, d, i, j, l = len(w), w + w, 0, 1, 0
    while i < n and j < n and l < n:
        if d[i + l] == d[j + l]: l += 1; continue
        if d[i + l] > d[j + l]: i += l + 1
        else: j += l + 1
        if i == j: j += 1
        l = 0
    s = min(i, j)
    return d[s:s + n]

def N(w, k):
    """Different necklaces seen from w on, in k colors, not counting the white one."""
    w, seen = tuple(x % k for x in w), set()
    while any(w):
        c = least_turn(w)
        if c in seen: break
        seen.add(c)
        w = tuple((w[i] - w[i - 1]) % k for i in range(len(w)))
    return len(seen)

def stretch(w, q):
    return tuple(y for x in w for y in (x,) + (0,) * (q - 1))

def prime(k): return k > 1 and all(k % d for d in range(2, k))
def power(q, p):
    while q % p == 0: q //= p
    return q == 1

def necklace():
    rng, tests, bad = random.Random(5), 0, 0
    for p, qs, longest in ((2, (2, 4, 8), 9), (3, (3, 9), 6), (5, (5,), 5), (7, (7,), 4), (11, (11,), 3)):
        for n in range(1, longest + 1):
            words = (list(itertools.product(range(p), repeat=n)) if p ** n <= 700
                     else [tuple(rng.randrange(p) for _ in range(n)) for _ in range(250)])
            for w in words:
                for q in qs:
                    tests += 1
                    bad += N(stretch(w, q), p) != q * N(w, p)
    print(f"necklace: {tests} stretches by powers of a prime number of colors; failures: {bad}")
    assert bad == 0

    rings = [(1,), (1, 0), (1, 0, 0), (1, 0, 0, 0, 0, 0), (0, 1, 1), (1, 2), (0, 1, 1, 0, -1, -1), (0, 1, 1, 0)]
    wrong = 0
    for k in range(2, 13):
        for q in range(1, 13):
            works = all(N(stretch(w, q), k) == q * N(w, k) for w in rings)
            wrong += works != (q == 1 or (prime(k) and power(q, k)))
    print(f"necklace: 2-12 colors, stretches 1-12; disagreements with Theorem 4: {wrong}")
    assert wrong == 0

    counts = {n: N((1,) + (0,) * (n - 1), 2) + (n & (n - 1) == 0) for n in range(1, 38)}
    first = next(n for n in counts if n & (n - 1) and counts[n] & (counts[n] - 1))
    print(f"necklace: one black bead among n, white necklace included: {list(counts.values())[:11]} ...")
    print(f"necklace: first length, not a power of two, whose count is not a power of two: {first}, with {counts[first]}")
    assert (first, counts[first]) == (37, 87382)

if __name__ == "__main__":
    staircase()
    necklace()
    print("all checks passed")
