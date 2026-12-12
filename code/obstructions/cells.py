"""Pivot 2. Four-symbol CA, ordinary sites and a single boundary site."""
from itertools import permutations
import numpy as np
from raw import words, verify

PERMS = list(permutations(range(4)))

def table(p,w):
    return np.array([[p[0] if a==0 else p[1+(a-1+w*s)%3]
                      for a in range(4)] for s in range(3)])

def rule(m,p,b):
    f = np.zeros(4**m,dtype=np.int64)
    x = words(2*m)
    for i in range(m):
        s = np.maximum(((x >> (2*((i-1)%m))) & 3)-1,0)
        a = (x >> (2*i)) & 3
        local = table(b,(-1)**(m+1)) if i==0 else table(p,1)
        f |= local[s,a] << (2*i)
    return f

def scan():
    for m in range(2,7):
        wins = []
        shortest = []
        for i,p in enumerate(PERMS):
            for j,b in enumerate(PERMS):
                masks,lens = verify(rule(m,p,b),'scan',False)
                assert min(map(int.bit_count,masks))==max(map(int.bit_count,masks))==4
                assert len(lens)%2==1
                if len(lens)==1:
                    wins.append((i,j))
                shortest.append((lens[0],i,j))
        print('m',m,'rules',len(shortest),'wins',wins,'largest girth and indices',max(shortest))
        _,i,j = max(shortest)
        verify(rule(m,PERMS[i],PERMS[j]), 'girth winner')
if __name__=='__main__':
    scan()
