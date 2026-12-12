"""Pivot 1. Test three shifts and every permutation exponent."""
from math import gcd
import numpy as np
from raw import words, verify

def generator(n):
    q = 1<<n
    for poly in range(q+1, 2*q, 2):
        series = []
        u = 1
        for _ in range(q-1):
            series.append(u)
            u <<= 1
            if u>=q:
                u ^= poly
            if u==1:
                break
        if len(series)==q-1 and u==1:
            assert sorted(series)==list(range(1,q))
            return poly, np.asarray(series)
    raise AssertionError

def product(a,b,log,exp):
    return np.where((a==0)|(b==0),0,exp[(log[a]+log[b]) % len(exp)])

def test(n):
    q = 1<<n
    x = words(n)
    poly,exp = generator(n)
    log = np.zeros(q,dtype=np.int64)
    log[exp] = words(n)[:-1]
    mul = product(x,2,log,exp)
    assert np.array_equal(mul[exp],np.roll(exp,-1))
    join = mul.copy()
    join[0],join[1] = join[1],join[0]
    # For h(y)=(y+a)^k, a=1 is not WLOG when splice is fixed at 1.
    for a in (0,1,2):
        count = 0
        smallest = n
        for k in range(1,q-1):
            if gcd(k,q-1)!=1:
                continue
            h = np.where(x==a,0,exp[(k*log[x^a])%(q-1)])
            assert len(np.unique(h))==q
            before = np.bitwise_xor.reduce(product(h,h[mul],log,exp))
            after = np.bitwise_xor.reduce(product(h,h[join],log,exp))
            assert before==0 and after==product(h[0]^h[1],h[0]^h[2],log,exp)!=0
            f = np.empty(q,dtype=np.int64)
            f[h] = h[join]
            masks,lens = verify(f,'power',False)
            assert lens==[q] and max(masks)==q-1
            smallest = min(smallest,masks.count(q-1))
            count += 1
        print(f'n={n} modulus={poly:#x} a={a} exponents={count} bij=True cycle={q}',
              f'degree={n} minimum_full_rows={smallest}')
    verify(f, 'last chart')
    # Check the inverse identity of the last exponent.
    assert all(product(h[x^a],x,log,exp)[1:]==1)

if __name__=='__main__':
    for n in range(4,13):
        test(n)
