"""Raw check of the supplied n=5 witness. Standard library only."""
from collections import Counter

# Delete the output's own bit before indexing. Leftmost character is entry 0.
ROWS = (
    "1000110011111000",
    "1000101110101001",
    "0110110010011001",
    "0111011010000110",
    "0010001111010011",
)


def bridoux(x):
    out = 0
    for j, row in enumerate(ROWS):
        index = sum(((x >> i) & 1) << k
                    for k, i in enumerate(i for i in range(5) if i != j))
        out |= int(row[index]) << j
    return out


def require(value, message):
    if not value:
        raise ValueError(message)


def check(n, function):
    size = 1 << n
    states = range(size)
    table = [function(x) for x in states]
    require(sorted(table) == list(states), "not bijective")
    inversions = sum(table[x] > table[y] for x in states for y in range(x+1, size))
    seen = set()
    cycles = []
    for start in states:
        if start in seen:
            continue
        cycle = []
        x = start
        while x not in seen:
            cycle.append(x)
            seen.add(x)
            x = table[x]
        require(x == start, "orbit failed to close")
        cycles.append(cycle)
    require(inversions % 2 == (size - len(cycles)) % 2 == 1, "sign check failed")
    inputs = [set() for _ in range(n)]
    for x in states:
        for i in range(n):
            diff = table[x] ^ table[x ^ (1 << i)]
            for j in range(n):
                if (diff >> j) & 1:
                    inputs[j].add(i)
    degree = max(map(len, inputs))
    require(degree <= 4, "in-degree exceeds four")
    require(len(cycles) == 1 and len(cycles[0]) == size, "not Hamiltonian")
    print(f"n={n} states={size} bijective=True inversions={inversions} sign=-1")
    print("cycle length -> count", dict(Counter(map(len, cycles))))
    print("orbit", *cycles[0], cycles[0][0])
    print("essential inputs by output", [sorted(s) for s in inputs])
    print("max in-degree", degree, "self-loops", [j for j in range(n) if j in inputs])
    print("PASS")


if __name__ == "__main__":
    check(5, bridoux)
