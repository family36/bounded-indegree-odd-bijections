"""Raw truth table checks. Columns and rows are numbered from the low bit."""
import numpy as np

def verify(table, label, emit=True):
    f = np.asarray(table, dtype=np.int64)
    size = len(f)
    n = size.bit_length() - 1
    assert f.shape == (1 << n,) and f.min() >= 0 and f.max() < size
    assert np.all(np.bincount(f, minlength=size) == 1)
    masks = [0]*n
    for j in range(n):
        halves = f.reshape(-1, 2, 1 << j)
        diff = int(np.bitwise_or.reduce((halves[:,0] ^ halves[:,1]).ravel()))
        for i in range(n):
            masks[i] |= ((diff >> i) & 1) << j
    visited = bytearray(size)
    lengths = []
    for x in range(size):
        if not visited[x]:
            u = x
            k = 0
            while not visited[u]:
                visited[u] = 1
                k += 1
                u = int(f[u])
            assert u == x
            lengths.append(k)
    assert sum(lengths) == size
    if emit:
        print(label, f'n={n} bij=True cycles={len(lengths)} max={max(lengths)}',
              f'H={len(lengths)==1} degree={max(map(int.bit_count,masks))}',
              'loops=' + str([i for i,r in enumerate(masks) if r>>i & 1]),
              'inputs(hex)=' + ','.join(format(r, 'x') for r in masks))
    return masks, sorted(lengths)

def words(n):
    return np.arange(1 << n, dtype=np.int64)

