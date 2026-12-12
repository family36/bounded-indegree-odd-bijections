"""Independent raw verifier for twisted and controlled rings, including postprocessing."""
from ast import literal_eval
from pathlib import Path
from verify import check, post, WITNESSES

def word(x,n):
    # On the wrap edge swap the two possible rotations for even m.
    # For odd n the high bit selects an active or deleted wrap edge.
    m = n//2
    z = x // (4**m)
    cells = [(x >> (2*j))&3 for j in range(m)]
    out = z * 4**m
    for j,a in enumerate(cells):
        b = cells[(j+1)%m]
        lut = '0123012302310312'
        if j == m-1:
            if m%2==0:
                lut = '0123012303120231'
            if n%2 and not z:
                lut = '0123012301230123'
        out += int(lut[4*b+a])*4**j
    return out

def load():
    data = dict(WITNESSES)
    for line in Path('extend.txt').read_text(encoding='utf-16' if
                Path('extend.txt').read_bytes().startswith(b'\xff\xfe') else 'utf-8-sig').splitlines():
        a,order = line.split('[',1)
        p, c = order.split(']')
        n = int(a.split()[0])
        assert n not in data
        data[n] = (literal_eval('['+p+']'),int(c))
    return data

if __name__=='__main__':
    data = load()
    assert sorted(data)==list(range(4,19))
    for n in sorted(data):
        p, c = data[n]
        assert sorted(p)==list(range(n)) and 0<=c<1<<n
        T = [word(x,n) for x in range(1<<n)]
        print('base',end=' ')
        b,o,h,D = check(n,T)
        assert b and o and not h
        m = n//2
        expected = [{(2*j+i)%(2*m) for i in range(4)} for j in range(m) for _ in range(2)]
        if n%2:
            expected[-1].add(n-1)
            expected[-2].add(n-1)
            expected.append({n-1})
        assert D==expected
        print('post',end=' ')
        b,o,h,E = check(n,[post(y,p,c) for y in T])
        assert b and o and h and E==[expected[j] for j in p]
    print('All checks passed.')
