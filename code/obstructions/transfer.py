"""Temporal transfer graphs. Vertices are complete periodic trit signals."""
import numpy as np
from cells import PERMS, table

def edges(t,p,w):
    local = table(p,w)
    x = np.arange(3**t)
    start = np.arange(4)[:,None]
    a = np.broadcast_to(start,(4,len(x)))
    y = np.zeros_like(a)
    for i in range(t):
        y += (3**i)*np.maximum(a-1,0)
        a = local[(x//3**i)%3,a]
    r,c = np.where(a==start)
    return c,y[r,c]

def dist(n,src,dst,start):
    d = np.full(n,n+1)
    d[start] = 0
    while True:
        mask = d[src]+1 < d[dst]
        if not np.any(mask):
            return d
        np.minimum.at(d,dst[mask],d[src[mask]]+1)

def test(limit):
    for i,p in enumerate(PERMS):
        best = np.full((2,24),10**9)
        for t in range(1,limit+1):
            src,dst = edges(t,p,1)
            v = src[src==dst]
            if not len(v):
                continue
            n = 3**t
            pairs = [(dist(n,src,dst,u),dist(n,dst,src,u)) for u in v]
            for k,w in enumerate((1,-1)):
                for j,b in enumerate(PERMS):
                    if best[k,j]<=2:
                        continue
                    x,y = edges(t,b,w)
                    for f,g in pairs:
                        mask = (f[x]<=n)&(g[y]<=n)
                        if np.any(mask):
                            best[k,j] = min(best[k,j],1+min(f[x[mask]]+g[y[mask]]))
        print(i,p,'max pump threshold',best[best<10**9].max(initial=0),'missing',
              [list(np.nonzero(row==10**9)[0].tolist()) for row in best],flush=True)
if __name__=='__main__':
    test(7)
