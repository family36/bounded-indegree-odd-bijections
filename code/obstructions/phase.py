"""Pivot 3. Check exact phase and arbitrary modular lifts on every Round 1 example."""

import numpy as np
from raw import verify, words

# n, output bit order, XOR. Transcribed from Round 1 join.txt and extend.txt.
PARAMS = {
4: ([0,2,3,1],9),
5: ([0,3,2,4,1],6),
6: ([1,4,2,5,3,0],16),
7: ([3,4,0,6,2,1,5],59),
8: ([3,4,0,6,2,7,1,5],195),
9: ([3,4,0,6,2,8,1,7,5],248),
10: ([1,7,9,5,6,4,2,0,3,8],515),
11: ([9,4,1,3,6,0,8,2,10,7,5],535),
12: ([10,4,1,3,6,0,8,2,11,9,7,5],1659),
13: ([11,8,12,5,3,1,2,0,4,7,6,10,9],3849),
14: ([7,13,5,11,12,1,4,9,10,6,2,0,3,8],5781),
15: ([10,13,4,14,7,3,5,0,8,12,2,6,11,1,9],30720),
16: ([13,6,9,12,3,7,15,4,1,2,11,14,5,10,0,8],62719),
17: ([7,9,16,2,5,14,8,1,0,11,13,3,15,10,6,4,12],87522),
18: ([15,8,0,7,6,9,1,17,16,10,14,2,11,13,12,4,5,3],238906)
}

def example(n):
    p,c = PARAMS[n]
    x = words(n)
    m = n//2
    z = x>>(2*m)
    out = z<<(2*m)
    for i in range(m):
        a = (x>>(2*i))&3
        s = np.maximum(((x>>(2*((i+1)%m)))&3)-1,0)
        if i==m-1:
            s *= (-1)**(m+1)
            if n%2:
                s *= z
        out |= np.where(a>0,1+(a-1+s)%3,0)<<(2*i)
    return c ^ sum(((out>>j)&1)<<i for i,j in enumerate(p))

def transform(x,walsh):
    y = x.copy()
    for j in range(len(x).bit_length()-1):
        z = y.reshape(-1,2,1<<j)
        if walsh:
            a,b = z[:,0].copy(),z[:,1].copy()
            z[:,0],z[:,1] = a+b,a-b
        else:
            z[:,1] -= z[:,0]
    return y

def independent(rows):
    n = len(rows)
    bad = [0]*n
    for mask in rows:
        for j in range(n):
            if (mask>>j)&1:
                bad[j] |= mask
    def pick(avail):
        if avail==0:
            return []
        j = (avail&-avail).bit_length()-1
        return max([j]+pick(avail & ~bad[j]),pick(avail^(1<<j)),key=len)
    return pick((1<<n)-1)

def phase_test(f,label):
    rows,lens = verify(f,label)
    n = len(rows)
    size = 1<<n
    d = max(map(int.bit_count,rows))
    assert lens==[size]
    rank = np.empty(size,dtype=np.int64)
    u = 0
    for k in range(size):
        rank[u],u = k,int(f[u])
    assert u==0
    bits = independent(rows)
    s = len(bits)
    assert s*(1+d*(d-1))>=n
    local = sum(((words(s)>>k)&1)<<j for k,j in enumerate(bits))
    weights = np.fromiter(map(int.bit_count,range(size)),dtype=np.int64)
    for name,A,step in [('rank',rank,1),
                        ('lift', (3*rank+7)%size + size*((words(n)*17+11)%31-15),3)]:
        dr = A[f]-A-step
        assert np.all(dr%size==0)
        carry = dr//size
        assert carry.sum()==-step
        # Select one slice with odd sum and verify the restriction is affine.
        mask = int(local[-1])
        base = np.flatnonzero(np.bincount(words(n)&~mask,carry%2).astype(int)%2)[0]
        Q = base|local
        Y = f[Q]
        model = np.full(len(Q),Y[0])
        for j in range(s):
            model ^= (words(s)>>j&1)*(Y[1<<j]^Y[0])
        assert np.array_equal(model,Y)
        assert np.all(transform(carry[Q],True)%2==1)
        K = np.count_nonzero(transform(A,True)[1:])
        L = np.count_nonzero(transform(A[Q],True)[1:])
        R = np.count_nonzero(transform(A[Y],True)[1:])
        assert L<=K and R<=K and L+R>=2**s-1 and 2*K>=2**s-1
        coeff = transform(A,False)
        mod_degrees = [int(max(weights[coeff%(1<<k)!=0])) for k in range(1,n+1)]
        assert all(d*h>=k for k,h in enumerate(mod_degrees,1))
        # The parity of the phase is independent of the choice of odd step,
        # up to a constant. A highest odd monomial forces many Walsh terms.
        h = mod_degrees[0]
        high = int(np.flatnonzero((weights==h)&(coeff%2==1))[0])
        face = words(n)[(words(n)&~high)==0]
        assert np.all(transform(A[face],True)%2==1)
        assert K >= (1<<h)-1
        if name=='rank':
            for j in range(1,n):
                bit = (rank>>j)&1
                delta = bit ^ bit[f]
                assert int(delta.sum())==1<<(n-j)
                deg = int(max(weights[transform(bit,False)%2==1]))
                assert (d-1)*deg>=j
        print(name,'free',bits,'base',base,'nonconstant Walsh',K,'slice',L,R,
              'mod degrees',mod_degrees)
    return d

if __name__=='__main__':
    for n in range(4,19):
        assert phase_test(example(n),'R1')==4+n%2
        # A linear Gray encoding of the usual counter as a low-sparsity control.
        gray = words(n)^(words(n)>>1)
        f = np.empty_like(gray)
        f[gray] = np.roll(gray,-1)
        assert phase_test(f,'Gray')==n
