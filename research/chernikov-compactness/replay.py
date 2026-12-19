from itertools import combinations, permutations


unit = tuple(range(4))


def multiply(x, y):
    return tuple(x[y[i]] for i in range(4))


def even(x):
    return sum(x[i] > x[j] for i in range(4) for j in range(i + 1, 4)) % 2 == 0


def abelian(group):
    return all(multiply(x, y) == multiply(y, x) for x in group for y in group)


A4 = [x for x in permutations(range(4)) if even(x)]
V4 = {x for x in A4 if multiply(x, x) == unit}
assert len(V4) == 4 and abelian(V4)
x = (1, 2, 0, 3)
eligible = []
for size in range(1, len(A4) + 1):
    for elements in combinations(A4, size):
        subgroup = set(elements)
        if x in subgroup and unit in subgroup and all(
            multiply(a, b) in subgroup for a in subgroup for b in subgroup
        ):
            eligible.append(subgroup)
            part = subgroup & V4
            assert abelian(part)
            assert len(subgroup) % len(part) == 0 and len(subgroup) // len(part) <= 3

best = len(A4) // max(len(group) for group in (
    set(elements) for size in range(1, len(A4) + 1)
    for elements in combinations(A4, size)
) if unit in group and abelian(group) and all(
    multiply(a, b) in group for a in group for b in group
))
assert best == 3
print(f"Checked {len(eligible)} subgroups of A4 containing the marked 3-cycle.")
print(f"Best index for derived length at most 1 in A4: {best}.")
print(f"Index for derived length 0 in A4: {len(A4)}.")
