"""Attempt 0. One binary clock bit per trit edge."""
import numpy as np
from raw import verify, words

def lift(s):
    x = words(3*s)
    z = x & ((1<<s)-1)
    y = x >> s
    f = (z+1) % (1<<s)
    for i in range(s):
        a = (y >> (2*i)) & 3
        b = (y >> (2*((i+1)%s))) & 3
        w = -1 if i==s-1 and s%2==0 else 1
        u = (z >> i & 1)*w*np.maximum(b-1,0)
        f |= np.where(a==0,0,1+(a-1+u)%3) << (s+2*i)
    return f

def tour(f,s):
    p = words(2*s)<<s
    for _ in range(1<<s):
        p = f[p]
    assert np.all(p % (1<<s) == 0)
    return p>>s

def main():
    for s in range(2,7):
        f = lift(s)
        deg, cycles = verify(f, 'bare')
        assert len(cycles)%2 == 1 and len(cycles) >= 2**s
        assert max(map(int.bit_count,deg)) == max(s,5)
        p = tour(f,s)
        _, small = verify(p, 'return')
        assert [k<<s for k in small] == cycles
        if s>=3:
            assert p[9] == 9 + pow(2,s-1,3)
        hits = []
        for mask in range(1,4):
            c = mask*((4**s-1)//3)
            g = f ^ (c<<s)
            _, lengths = verify(g, 'xor'+str(mask))
            _, short = verify(tour(g,s),'return',False)
            assert [k<<s for k in short] == lengths and len(short)%2
            if len(short)==1:
                hits.append(mask)
        print('s',s,'uniform mixer hits',hits)

if __name__=='__main__':
    main()
