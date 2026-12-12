"""Postcompose the cell map with local output rewiring and translations."""
import numpy as np
from numba import njit


@njit
def build(m):
    out = np.zeros(4**m,np.int64)
    for x in range(len(out)):
        for j in range(m):
            a = (x>>(2*j))&3
            b = (x>>(2*((j+1)%m)))&3
            if a:
                out[x] |= (1+(a-1+max(0,b-1))%3)<<(2*j)
    return out

@njit
def search(f, perms, masks):
    N = len(f)
    table = np.zeros(N,np.int64)
    for t in range(len(perms)):
        for y in range(N):
            a = 0
            for i in range(perms.shape[1]):
                a |= ((f[y]>>perms[t,i])&1)<<i
            table[y] = a
        for mask in masks:
            x = mask
            length = 1
            while x and length < N:
                x = table[x]^mask
                length += 1
            if length == N and x == 0:
                return t, mask
    return -1, -1

def find(m):
    f = build(m)
    n = 2*m
    ps = [np.arange(n),np.arange(n)^1]
    rng = np.random.default_rng(1001)
    ps.extend(rng.permutation(n) for _ in range(40))
    ps = np.array(ps)
    masks = np.arange(1,4**m)
    t, mask = search(f,ps,masks)
    print(m, t, None if t<0 else ps[t].tolist(), mask, flush=True)

if __name__ == '__main__':
    for m in (3,5,7):
        find(m)

