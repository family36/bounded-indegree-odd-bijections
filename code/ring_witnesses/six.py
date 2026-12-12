"""Standalone six-bit certificate. No imports."""
table = []
for x in range(64):
    a,b,c = x%4,(x//4)%4,x//16
    s = '0123012302310312'
    u,v,w = int(s[a+4*b]),int(s[b+4*c]),int(s[c+4*a])
    low = (u//2, w%2, v%2, w//2, 1-v//2, u%2)
    table.append(sum(bit<<i for i,bit in enumerate(low)))
assert sorted(table)==list(range(64))
rows = [[j for j in range(6) if any(((table[x]^table[x^(1<<j)])>>i)&1
        for x in range(64))] for i in range(6)]
assert max(map(len,rows))==4
print('inputs',rows,'self-loops',[i for i in range(6) if i in rows[i]])
x = 0
orbit = []
for _ in range(64):
    orbit.append(x)
    x = table[x]
assert x==0 and sorted(orbit)==list(range(64))
for k in range(0,64,16):
    print(*orbit[k:k+16])
print('return',x,'bijection, single cycle, degree 4')
