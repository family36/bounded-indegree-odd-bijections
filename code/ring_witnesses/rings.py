"""Cyclic windows and two-bit cells. Enumerate normalized rules, test by full orbits."""
from itertools import combinations, permutations, product
import numpy as np
from numba import njit

@njit
def analyze(tab, indices, step):
    N, m = indices.shape
    seen = np.zeros(N, np.uint8)
    cycles = 0
    for x in range(N):
        if seen[x]:
            continue
        cycles += 1
        u = x
        while not seen[u]:
            seen[u] = 1
            y = 0
            for j in range(m):
                y |= int(tab[indices[u,j]]) << (step*j)
            u = y
        if u != x:
            return -1
    return cycles

@njit
def sweep(rules, idx, step):
    count = 0
    odd = 0
    first = -1
    for k in range(len(rules)):
        c = analyze(rules[k], idx, step)
        if c > 0:
            count += 1
            if c % 2:
                odd += 1
                if first < 0:
                    first = k
    return count, odd, first

def test(rules, n, offsets, step):
    x = np.arange(1<<n, dtype=np.int32)
    idx = np.empty((1<<n, n//step), np.uint8)
    for j in range(n//step):
        idx[:,j] = sum(((x >> ((a+j*step)%n))&1)<<i for i,a in enumerate(offsets))
    cnt, odd, k = sweep(rules, idx, step)
    print(step,n,offsets,cnt,odd,'' if k<0 else ''.join(map(str,rules[k])),flush=True)

if __name__ == '__main__':
    binary = np.zeros((6435,16), np.uint8)
    for i, ones in enumerate(combinations(range(1,16),8)):
        binary[i,list(ones)] = 1
    cells = np.array([tuple(range(4))+p+q+r for p,q,r in
                      product(permutations(range(4)),repeat=3)], np.uint8)
    print('step n taps bijective odd first_odd_table')
    for n in range(6,17):
        taps = [(0,1,2,3)]
        if n <= 10:
            taps = [a for a in combinations(range(n),4) if
                    a == min(tuple(sorted((s*r+t)%n for r in a))
                             for s in (1,-1) for t in range(n))]
        for a in taps:
            test(binary, n, a, 1)
        if n%2==0:
            test(cells, n, (0,1,2,3), 2)
