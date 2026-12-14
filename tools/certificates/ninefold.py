"""Print packed rows and a candidate inverse for J2.Ninefold.Rank.

The Lean checker reconstructs the matrix from the full integer variation
and checks its left inverse entry by entry. No external packages are needed.
"""


def product(p, q):
    return [sum(p[j] * q[i-j] for j in range(i+1)) for i in range(22)]


def condition(l, a, b, c, d):
    determinant = a*c - b*b
    skew = a*a*d - 3*a*b*c + 2*b**3
    minor = l*c - a*b
    cubic = 2*l*a*d - 3*l*b*c - 2*a*a*c + 3*a*b*b
    return 2*determinant*cubic - 3*skew*minor


def matrix():
    head = [1, 5, 2, 8, 9, 10, 10, 1, 3, 0, 0]
    k = head + [-x for x in head]
    rows = []
    for q, power, start in [(2, k, 10), (3, product(k, k), 14)]:
        next_power = product(power, k)
        for i in range(start, 22):
            assert next_power[i] % 11 == 0
            rows.append([next_power[i] // 11] +
                        [q*power[i-j] if j <= i else 0 for j in range(2, 22)])
    value = condition(*k[5:10])
    assert value % 11 == 0
    last = [value // 11] + [0] * 20
    for i in range(5, 10):
        changed = k.copy()
        changed[i] += 11
        last[i-1] = (condition(*changed[5:10]) - value) // 11
    return rows + [last]


def inverse(rows):
    n = len(rows)
    data = [row + [int(i == j) for j in range(n)] for i, row in enumerate(rows)]
    for i in range(n):
        j = next(j for j in range(i, n) if data[j][i] % 11)
        data[i], data[j] = data[j], data[i]
        scale = pow(data[i][i], -1, 11)
        data[i] = [(x * scale) % 11 for x in data[i]]
        for j in range(n):
            if j != i:
                factor = data[j][i]
                data[j] = [(x - factor*y) % 11 for x, y in zip(data[j], data[i])]
    return [row[n:] for row in data]


def packed(name, rows):
    print(f"def {name} : ℕ → ℕ")
    for i, row in enumerate(rows):
        print(f"  | {i} => 0x" + "".join(f"{x % 11:x}" for x in row[::-1]))
    print("  | _ => 0")


if __name__ == "__main__":
    rows = matrix()
    packed("direct", rows)
    print()
    packed("inverse", inverse(rows))
