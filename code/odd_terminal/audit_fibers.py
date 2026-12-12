"""Five-bit terminal, two selector-dependent outputs. Check even relaxed covers."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product


def candidates(pair, twist):
    def values(x):
        a, b = x & 1, (x >> 1) & 1
        c, d = ((x >> pair[0]) & 1) ^ twist, (x >> pair[1]) & 1
        return (a+2*c, b+2*d, (a ^ b)+2*(c ^ d))
    rows = list(zip(*(values(x) for x in range(32))))
    groups = [[x for x in range(32) if rows[0][x] == i] for i in range(4)]
    for xs in product(*groups):
        if all(len({r[x] for x in xs}) == 4 for r in rows[1:]):
            yield sum(1 << x for x in xs), tuple(zip(*(sorted(xs, key=r.__getitem__)
                                                        for r in rows)))


def check(fibers, colors, counts):
    options = []
    for mask, triples in fibers:
        active = 0
        for x, y, z in triples:
            a, b, c = colors[x], colors[y], colors[z]
            if (b-a) % 3 == 2 or (a+b+c) % 3:
                break
            active += a != b
        else:
            options.append((mask, active % 2))
    if not any(d for m, d in options):
        return
    counts["has_odd_fiber"] += 1
    by_bit = [[t for t in options if t[0] >> x & 1] for x in range(32)]
    if not all(by_bit):
        return
    counts["all_states_covered"] += 1

    @cache
    def covers(remaining):
        if not remaining:
            return 1, 0
        x = (remaining & -remaining).bit_length()-1
        even = odd = 0
        for m, d in by_bit[x]:
            if (remaining & m) == m:
                pair = covers(remaining ^ m)
                even += pair[d]
                odd += pair[1-d]
        return even, odd

    even, odd = covers(2**32 - 1)
    counts["even_covers"] += even
    counts["odd_covers"] += odd
    if odd:
        # Only materialize odd covers. Complement labels to send part 0 to 000.
        def walk(r, parity, parts):
            if not r:
                test_labels(parts, counts)
                return
            x = (r & -r).bit_length()-1
            for m, d in by_bit[x]:
                if (r & m) == m and covers(r ^ m)[parity ^ d]:
                    walk(r ^ m, parity ^ d, parts+[m])
        walk(2**32 - 1, 1, [])


def test_labels(parts, counts):
    rows = []
    for group in combinations(range(1, 8), 4):
        w = sum(parts[i] for i in group)
        if any(all(((w >> x) ^ (w >> (x ^ (1 << i)))) & 1 == 0
                   for x in range(32)) for i in range(5)):
            rows.append(sum(1 << i for i in group))
    for rs in combinations(rows, 3):
        if len({tuple(r >> i & 1 for r in rs) for i in range(8)}) == 8:
            raise RuntimeError("unexpected hit", parts, rs)
    counts["rejected_labelings_of_covers"] += 1


def main():
    counts = Counter()
    for p in ((2, 3), (1, 2), (2, 0)):
        for twist in ([0, 1] if p != (2, 3) else [0]):
            fibers = list(candidates(p, twist))
            for i, j in combinations(range(5), 2):
                for t in sorted(set(permutations([0, 0, 1, 2]))):
                    colors = [t[(x >> i & 1)+2*(x >> j & 1)] for x in range(32)]
                    counts["settings"] += 1
                    check(fibers, colors, counts)
    print(dict(counts), "hits 0")


if __name__ == "__main__":
    main()
