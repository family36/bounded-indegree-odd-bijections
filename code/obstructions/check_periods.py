"""Independent scalar checker for all infinite progressions, no search imports."""
from itertools import permutations
from collections import Counter
import json

P = list(permutations(range(4)))

def witness(u,v,t,p,w):
    assert 0 <= u < 3**t and 0 <= v < 3**t
    for a in range(4):
        c = a
        for j in range(t):
            if (0,0,1,2)[c]!=v//3**j%3:
                break
            steps = (u//3**j%3)*w % 3
            for _ in range(steps):
                c = (0,2,3,1)[c]
            c = p[c]
        else:
            if c==a:
                return a
    raise AssertionError('bad edge')

def main():
    covered = set()
    threshold = 0
    largest_t = 0
    for i,j,r,t,path,pos,loop in json.load(open('periods.json',encoding='utf8')):
        assert 0<=i<24 and 0<=j<24 and 1<=t<=8
        assert len(path)%12==r and 0<=pos<len(path)
        assert len(loop)==13 and loop[0]==loop[-1]==path[pos]
        assert (i,j,r) not in covered
        covered.add((i,j,r))
        threshold = max(threshold,len(path))
        largest_t = max(largest_t,t)
        for copies in (0,1,2):
            v = path[:pos]+loop[:-1]*copies+path[pos:]
            m = len(v)
            w = 1 if m%2 else -1
            X = [witness(v[k-1],v[k],t,P[j] if k==0 else P[i],w if k==0 else 1)
                 for k in range(m)]
            a = X
            for step in range(t):
                a = [(P[i] if k else P[j])[0 if c==0 else
                      1+(c-1+(1 if k else w)*max(0,a[k-1]-1))%3]
                     for k,c in enumerate(a)]
            assert a==X
    pairs = Counter((i,j) for i,j,r in covered)
    full = sum(k==12 for k in pairs.values())
    print('progressions',len(covered),'complete pairs',full,
          'maximum start',threshold,'maximum temporal bound',largest_t)
    print('uncovered (9,20)',[r for r in range(12) if (9,20,r) not in covered])
    assert (len(covered),full,threshold)==(6532,506,33)

if __name__=='__main__':
    main()
