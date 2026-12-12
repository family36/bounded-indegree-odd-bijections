"""Independent raw definition checks. No search code or tables imported."""


WITNESSES = {
    6: ([1,4,2,5,3,0],16),
    10: ([1,7,9,5,6,4,2,0,3,8],515),
    14: ([7,13,5,11,12,1,4,9,10,6,2,0,3,8],5781)
}

def cell_word(x, n, edges=None):
    # Lookup for (current + 4*next), no field arithmetic.
    s = "0123012302310312"
    cells = [(x // (4**i)) % 4 for i in range(n//2)]
    return sum(4**i * int(s[a + 4*(cells[(i+1)%len(cells)] if
               edges is None or (edges>>i)&1 else 0)]) for i,a in enumerate(cells))

def post(y, order, mask):
    return sum((((y>>i)&1)^((mask>>j)&1))<<j for j,i in enumerate(order))

def check(n, table, verbose=True):
    N = 1<<n
    assert len(table) == N
    bij = len(set(table)) == N and min(table)==0 and max(table)==N-1
    deps = [set() for _ in range(n)]
    for j in range(n):
        diff = 0
        for x in range(N):
            diff |= table[x]^table[x^(1<<j)]
        for i in range(n):
            if (diff>>i)&1:
                deps[i].add(j)
    lengths = []
    if bij:
        seen = bytearray(N)
        for x in range(N):
            if not seen[x]:
                u, k = x, 0
                while not seen[u]:
                    seen[u] = 1
                    u, k = table[u], k+1
                assert u == x
                lengths.append(k)
        assert sum(lengths) == N
    odd = bij and (N-len(lengths))%2==1
    ham = bij and lengths==[N]
    if verbose:
        print(f'n={n} bij={bij} cycles={len(lengths)} longest={max(lengths,default=0)} odd={odd} Hamiltonian={ham} degree={max(map(len,deps))} loops={sum(i in r for i,r in enumerate(deps))}')
    return bij, odd, ham, deps

if __name__ == '__main__':
    for n in range(2,19,2):
        B = [cell_word(x,n) for x in range(1<<n)]
        print('ring',end=' ')
        b,o,h,D = check(n,B)
        assert b == o == (n%4==2) and not h
        assert D == ([{0,1},{1}] if n==2 else [{j%n for j in range(i//2*2,i//2*2+4)} for i in range(n)])
        if n in WITNESSES:
            p,c = WITNESSES[n]
            assert sorted(p)==list(range(n))
            print('post',end=' ')
            b,o,h,E = check(n,[post(y,p,c) for y in B])
            assert b and o and h and E == [D[i] for i in p]
            print('essential inputs', [sorted(r) for r in E])

