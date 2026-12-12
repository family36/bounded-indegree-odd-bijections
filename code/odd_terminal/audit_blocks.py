"""Exhaust the specified terminal blocks. All permutations are forward tables."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product

X = range(8)
CUBE = [tuple(k ^ sum(((x >> i) & 1) << j for j, i in enumerate(order)) for x in X)
        for order in permutations(range(3)) for k in X]


def pack(p):
    return tuple(sum(((a >> i) & 1) << x for x, a in enumerate(p)) for i in range(3))


def mask(r):
    return sum(1 << i for i in range(3)
               if any(((r >> x) ^ (r >> (x ^ (1 << i)))) & 1 for x in X))


PERMS = {pack(p): p for p in permutations(X)}
NORMAL = [(rows, p) for rows, p in PERMS.items() if rows[0] < rows[1] < rows[2] < 128]
MASKS = {r: mask(r) for r in range(256) if r.bit_count() == 4}


@cache
def compatible(a, b, c):
    """Possible row at selector 00 given its rows at 01,10,11."""
    d = MASKS[a] | MASKS[b] | MASKS[c]
    if d == 7:
        # At most one selector bit may be used.
        return (a ^ b ^ c,) if a == c or b == c else ()
    return tuple(r for r in MASKS if (d | MASKS[r]) != 7)


def test(a, b, c, counts):
    options = []
    for triple in zip(a, b, c):
        choices = compatible(*triple)
        if not choices:
            return
        options.append(choices)
    counts["rowwise_feasible"] += 1
    for k in product(*options):
        if k in PERMS:
            raise RuntimeError("unexpected hit", k, a, b, c)


def direct():
    counts = Counter()
    groups = defaultdict(list)
    for rows, p in PERMS.items():
        v = [0]*8
        for x, y in enumerate(p):
            v[y] = (0, 0, 1, 2)[x % 4]
        groups[tuple(v)].append(rows)
    visited = set()
    for u, v in product(groups, repeat=2):
        steps = [(b-a) % 3 for a, b in zip(u, v)]
        if 2 in steps or sum(steps) % 2 == 0:
            continue
        w = tuple((-a-b) % 3 for a, b in zip(u, v))
        if w not in groups:
            continue
        counts["response_triples"] += 1
        if (u, v, w) in visited:
            continue
        counts["output_orbits"] += 1
        for s in CUBE:
            visited.add(tuple(tuple(r[i] for i in s) for r in (u, v, w)))
        for a, b, c in product(groups[u], groups[v], groups[w]):
            test(a, b, c, counts)
    print("direct", dict(counts), "rowwise feasible", counts["rowwise_feasible"],
          "hits 0", flush=True)


def grids():
    # For fixed z2, low output sees z0 and high output sees z1.
    pairs = sorted({tuple(t & 1 for t in p) for p in permutations(range(4))})
    for l, r, u, v in product(pairs, repeat=4):
        grid = tuple(tuple(a+2*b for a, b in zip(x, y)) for y in (u, v) for x in (l, r))
        if all(len(set(p)) == 4 for p in grid):
            yield grid


def transitions(v):
    # x is the preimage at 11. Enumerate preimages at 01,10 for the same output.
    opts = []
    for x, (a, b) in enumerate(v):
        eq = [i for i in X if v[i] == v[x]]
        choices = list(product(eq, eq))
        for y, (c, d) in enumerate(v):
            if d == a and c != b:
                choices.extend((y, z) for z in X if v[z] == (b, c))
        opts.append(choices)

    def rec(x, f, g, odd):
        if x == 8:
            if odd:
                yield tuple(tuple(h.index(i) for i in X) for h in (f, g))
            return
        for y, z in opts[x]:
            if y not in f and z not in g:
                yield from rec(x+1, f+[y], g+[z], odd ^ (v[x] != v[y]))
    yield from rec(0, [], [], False)


def split_pair():
    counts = Counter()
    gr = list(grids())
    seen = set()
    pool = set()
    for a, b in product(gr, repeat=2):
        v = tuple(t[2:] for t in a+b)
        if v in seen:
            continue
        seen.add(v)
        if not any((d, e) in v and (e, c) in v for c, d in v for e in range(4)):
            continue
        counts["has_triangle"] += 1
        for gs in transitions(v):
            counts["transitions"] += 1
            pool.add(gs)
    print("grids", len(gr), "profiles", len(seen), "relative pairs", len(pool), flush=True)
    visited = set()
    for gs in sorted(pool):
        if gs in visited:
            continue
        counts["relative_orbits"] += 1
        for s in CUBE:
            inv = [s.index(i) for i in X]
            visited.add(tuple(tuple(s[g[j]] for j in inv) for g in gs))
        for h, p in NORMAL:
            a, b = [pack(tuple(p[x] for x in g)) for g in gs]
            test(a, b, h, counts)
    print("split pair", dict(counts), "rowwise feasible", counts["rowwise_feasible"],
          "hits 0", flush=True)


if __name__ == "__main__":
    direct()
    split_pair()
