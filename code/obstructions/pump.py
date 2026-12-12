"""Extend periodic space-time diagrams by inserting interior circuits."""
import numpy as np
from transfer import PERMS, edges

def graph(t,p):
    g = [[] for _ in range(3**t)]
    x,y = edges(t,p,1)
    for a,b in zip(x.tolist(),y.tolist()):
        g[a].append(b)
    return g

def closed(g,period):
    # Remove vertices with no arbitrarily long continuation.
    live = set(i for i,row in enumerate(g) if row)
    while True:
        new = {u for u in live if any(v in live for v in g[u])}
        if new==live:
            break
        live = new
    loops = []
    for v in live:
        reach = {v}
        for _ in range(period):
            reach = {w for u in reach for w in g[u] if w in live}
        if v in reach:
            loops.append(v)
    return loops

def circuit(g,v,period):
    paths = {v:[v]}
    for _ in range(period):
        paths = {b:path+[b] for a,path in paths.items() for b in g[a]}
    return paths[v]

def cover(g,loops,defects,period,best,t,cert):
    # A marked signal v on a period-step interior loop splits the
    # path into an arbitrary interior prefix and suffix at the defect.
    rev = [[] for _ in g]
    for u,row in enumerate(g):
        for v in row:
            rev[v].append(u)
    for root in loops:
        if any(root//(3**k)+root%(3**k)*3**(t-k)<root for k in range(1,t)):
            continue  # fix time origin
        f = {(root,0):[root]}
        r = {(root,0):[root]}
        for src,adj in [(f,g),(r,rev)]:
            queue = list(src)
            for a,l in queue:
                for b in adj[a]:
                    state = (b,(l+1)%period)
                    if state not in src:
                        src[state] = src[a,l]+[b]
                        queue.append(state)
        back = {}
        for (b,l),d in r.items():
            back.setdefault(b,[]).append(d)
        for (u,l),d in f.items():
            for v,j,parity in defects[u]:
                for e in back.get(v,()):
                    m = len(d)+len(e)-1
                    if m%2==parity and m<best[j,m%period]:
                        best[j,m%period] = m
                        cert[j,m%period] = (t,e[::-1]+d[1:],len(e)-1,circuit(g,root,period))

def main(period=12,limit=8):
    bounds = []
    records = []
    for i,p in enumerate(PERMS):
        cert = {}
        best = np.full((24,period), 10**6)
        for t in range(1,limit+1):
            g = graph(t,p)
            loops = closed(g,period)
            if not loops:
                continue
            defects = [[] for _ in g]
            for j,b in enumerate(PERMS):
                for parity,w in enumerate((-1,1)):
                    x,y = edges(t,b,w)
                    for u,v in zip(x.tolist(),y.tolist()):
                        defects[u].append((v,j,parity))
            cover(g,loops,defects,period,best,t,cert)
        for (j,res),(t,path,pos,loop) in sorted(cert.items()):
            records.append([i,j,res,t,path,pos,loop])
        bounds.append(best)
        print(i,'complete',np.nonzero((best<10**6).all(axis=1))[0].tolist(),
              'covered',np.sum(best<10**6),'of',best.size,flush=True)
    A = np.array(bounds)
    print('total',np.sum(A<10**6),'of',A.size,'complete pairs',np.sum((A<10**6).all(axis=2)),
          'max start',A[A<10**6].max())
    for parity in (0,1):
        print('example missing (p,b,residue)',np.argwhere(A==10**6)[np.argwhere(A==10**6)[:,2]%2==parity][:5].tolist())
    import json
    with open('periods.json','w',encoding='utf8') as out:
        json.dump(records,out,separators=(',',':'))
    return A

if __name__=='__main__':
    main()
