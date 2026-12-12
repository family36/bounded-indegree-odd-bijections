"""Exhaustive small weighted-ring and selector checks, independent sign by inversions."""
from itertools import product
from math import prod
from verify import check

def raw(x, weights):
    m = len(weights)
    digits = [(x>>(2*i))&3 for i in range(m)]
    y = 0
    for i, (a, w) in enumerate(zip(digits,weights)):
        b = digits[(i+1)%m]
        # Apply the cycle (1 2 3) zero, one or two times.
        for _ in range((w*(0,0,1,2)[b])%3):
            a = (0,2,3,1)[a]
        y |= a<<(2*i)
    return y

def inversions(table):
    parity = 0
    seen = 0
    for y in table:
        parity ^= (seen>>(y+1)).bit_count()&1
        seen |= 1<<y
    return parity

def run():
    for m in range(1,6):
        counts = [0,0,0]
        for w in product(range(3),repeat=m):
            det = (1-(-1)**m*prod(w))%3
            T = [raw(x,w) for x in range(4**m)]
            b,o,h,D = check(2*m,T,False)
            assert b == (det!=0) and o == (det==2) and not h
            assert not b or inversions(T)==int(o)
            if m>=2:
                for j,d in enumerate(D):
                    start = 2*(j//2)
                    assert d == ({(start+i)%(2*m) for i in range(4)} if w[j//2] else {j})
            counts[det] += 1
        print('cells',m,'singular, even, odd',counts)
    for m in range(2,5):
        n = 3*m
        T = []
        for x in range(1<<n):
            z = x>>(2*m)
            w = [(z>>i)&1 for i in range(m)]
            w[-1] *= (-1)**(m+1)
            T.append((z<<(2*m))|raw(x,w))
        print('one selector per edge',end=' ')
        b,o,h,D = check(n,T)
        assert b and o and not h and inversions(T)==1
        assert D==[{(j-j%2+i)%(2*m) for i in range(4)}|{2*m+j//2}
                   for j in range(2*m)]+[{i} for i in range(2*m,n)]
    print('All checks passed.')

if __name__=='__main__':
    run()

