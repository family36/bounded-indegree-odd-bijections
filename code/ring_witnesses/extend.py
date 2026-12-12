"""Twist one edge if necessary. Optionally gate that edge with a high bit."""
import numpy as np
from numba import njit
from join import search

@njit
def make(n):
    m = n//2
    out = np.zeros(1<<n,np.int64)
    for x in range(len(out)):
        y = x & (1<<(2*m))
        for j in range(m):
            a = (x>>(2*j))&3
            b = (x>>(2*((j+1)%m)))&3
            s = 1
            if j == m-1:
                if m%2 == 0:
                    s = -1
                if n%2 and x>>(2*m)==0:
                    s = 0
            if a:
                y |= (1+(a-1+s*max(0,b-1))%3)<<(2*j)
        out[x] = y
    return out

def find(n):
    f = make(n)
    rng = np.random.default_rng(446)
    # Randomize masks too. Very small weights can miss whole blocks.
    for j in range(150):
        ps = np.array([rng.permutation(n)])
        masks = rng.choice(np.arange(1,1<<n),size=min(4096,(1<<n)-1),replace=False)
        i, c = search(f,ps,masks)
        if i>=0:
            print(n, j, ps[0].tolist(), c, flush=True)
            return
    print(n, 'no hit within budget', flush=True)

if __name__=='__main__':
    for n in (4,5,7,8,9,11,12,13,15,16,17,18):
        find(n)
