"""Search for a three-bit terminal block with a one-trit transfer property."""
from itertools import combinations, product
from collections import defaultdict

def rows():
    for c in combinations(range(8),4):
        yield sum(1<<i for i in c)

def make_gadgets():
    r = list(rows())
    ans = defaultdict(list)
    for a,b in product(r,repeat=2):
        if (a&b).bit_count()!=2:
            continue
        pairs = [[x for x in range(8) if ((a>>x)&1)+2*((b>>x)&1)==t] for t in range(4)]
        for p in product(*pairs):
            c = sum(1<<i for i in p)
            inv = [0]*8
            for x in range(8):
                inv[((a>>x)&1)+2*((b>>x)&1)+4*((c>>x)&1)] = (0,0,1,2)[x%4]
            ans[tuple(inv)].append((a,b,c))
    return ans

def mask(r):
    return sum((1<<i) for i in range(3) if any(((r>>x)^(r>>(x^(1<<i))))&1 for x in range(8)))

def main():
    gs = make_gadgets()
    masks = {a:mask(a) for a in rows()}
    print('transfer functions',len(gs))
    for v,w in product(gs,repeat=2):
        if any((b-a)%3==2 for a,b in zip(v,w)): continue
        u = tuple((-a-b)%3 for a,b in zip(v,w))
        if u not in gs or sum(a!=b for a,b in zip(u,v))%2==0:
            continue
        # Up to output permutation and complementation, normalize G1.
        for g in gs[v]:
            if not (g[0]<g[1]<g[2]<128):
                continue
            for h in gs[w]:
                if any(b!=c and (masks[b]|masks[c])==7 for b,c in zip(g,h)): continue
                for f in gs[u]:
                    if all(b==c or (masks[a]|masks[b]|masks[c])!=7 for a,b,c in zip(f,g,h)):
                        print('found',u,v,w,f,g,h)
                        return
    print('none in template')
if __name__=='__main__':
    main()

