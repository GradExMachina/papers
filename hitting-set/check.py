"""Exhaust the four-element experiment in the paper. Run with python3 check.py."""

from functools import lru_cache, reduce
from itertools import combinations, product
from operator import xor

COLORS = (1, 3, 6, 12)
PAIRS = ((0, 0), (0, 1), (1, 2), (2, 0), (1, 2))
DIRECTIONS = (1, 2, 4, 8, 15)
PRICES = ((1, 1, 1, 1), (2, 1, 1, 1))


def bit(word, i):
    return (word >> i) & 1


def linear(mask, word):
    return bin(mask & word).count("1") % 2


def families(prefix=(), start=0):
    """Edges are four-bit masks. Include the empty family and the empty edge."""
    yield prefix
    for e in range(start, 16):
        if all(e & f not in (e, f) for f in prefix):
            yield from families(prefix + (e,), e + 1)


def subset_sums(rows):
    sums = [0]
    for row in rows:
        sums += [s ^ row for s in sums]
    return sums


@lru_cache(None)
def matrices(left, right):
    """Cover every choice of incidence subsets for two consecutive elements."""
    # Subset zero means the element is undistinguished. Otherwise its sum
    # must be nonzero, and two required sums must be distinct for full rank.
    remaining = set(range(1 << (left + right)))
    candidates = []
    for rows in product(range(4), repeat=left + right):
        a, b = rows[:left], rows[left:]
        covered = set()
        for i, u in enumerate(subset_sums(a)):
            for j, v in enumerate(subset_sums(b)):
                if (not i or u) and (not j or v) and (not i or not j or u != v):
                    covered.add(i + (j << left))
        candidates.append(((a, b), covered))
    chosen = []
    while remaining:
        # Ties go to the lexicographically first tuple of row masks.
        pair, covered = max(candidates, key=lambda item: len(remaining & item[1]))
        assert remaining & covered
        chosen.append(pair)
        remaining -= covered

    # Independently check all prescribed parities on one common input.
    for i, j in product(range(1 << left), range(1 << right)):
        def image(pair):
            u, v = (subset_sums(rows)[s] for rows, s in zip(pair, (i, j)))
            return {(linear(u, x), linear(v, x)) for x in range(4)}

        assert any(len(image(pair)) == 2 ** (bool(i) + bool(j)) for pair in chosen)
    return chosen


def decode(others, rows, colors, inputs):
    """At each element, XOR the coefficients whose other colors are all one."""
    result = 0
    for i, incident in enumerate(others):
        x = (inputs >> (2 * (i // 2))) & 3
        terms = (linear(row, x) for row, rest in zip(rows[i], incident)
                 if colors & rest == rest)
        result |= reduce(xor, terms, 0) << i
    return result


def cancellation_example():
    # Bit order u, v, w, z. Both edges incident to u are private.
    others = ((2, 4), (1,), (1, 8), (4,))
    ones = ((1, 1), (1,), (1, 1), (1,))
    assert decode(others, ones, 0b0110, 0b0101) == 0b1000
    revised = ((1, 0),) + ones[1:]
    assert decode(others, revised, 0b0110, 0b0101) == 0b1001


def private_edges(others, selected, colors):
    """Try every choice of one private edge per member and every completion."""
    choices = [[rest for rest in incident if not rest & selected]
               for i, incident in enumerate(others) if bit(selected, i)]
    assert all(choices)
    for witnesses in product(*choices):
        completions = [r for r in colors if not r & selected
                       and all(r & rest == rest for rest in witnesses)]
        assert completions
        for r in completions:
            for i, incident in enumerate(others):
                assert any(r & rest == rest for rest in incident) == bit(selected, i)


def counter(active, budget):
    """Add the three activation bits and a padding zero, then compare."""
    def add(a, b):
        carry = 0
        result = []
        for u, v in zip(a, b):
            result.append(u ^ v ^ carry)
            carry = (u & v) ^ ((u ^ v) & carry)
        return result + [carry]

    leaves = [[bit(active, j)] for j in range(3)] + [[0]]
    digits = add(add(*leaves[:2]), add(*leaves[2:]))
    accept = 1
    for i, value in enumerate(digits):
        limit = bit(budget, i)
        accept = ((1 ^ value ^ limit) & accept) ^ ((1 ^ value) & limit)
    assert accept == (sum(row[0] for row in leaves) <= budget)
    return accept


def slot_table(costs):
    """Tabulate activation, collision and counter equations on their inputs."""
    owners = [i for i, cost in enumerate(costs) for _ in range(cost)]
    copies = range(len(owners))
    directions = [tuple(linear(DIRECTIONS[i], x) for i in copies) for x in range(16)]
    for size in range(4):
        for group in combinations(copies, size):
            assert len({tuple(o[i] for i in group) for o in directions}) == 2 ** size
            assert any(len({PAIRS[i][o[i]] for i in group}) == size for o in directions)

    budgets = [tuple(k for k in range(4) if counter(p, k)) for p in range(8)]
    table = []
    for selected in range(16):
        entries = []
        for orientation in directions:
            loads = [0, 0, 0]
            for i, owner in enumerate(owners):
                y, o = bit(selected, owner), orientation[i]
                loads[PAIRS[i][0]] += y & (1 ^ o)
                loads[PAIRS[i][1]] += y & o
            for active in range(8):
                valid = all(load <= bit(active, j) for j, load in enumerate(loads))
                entries.append(budgets[active] if valid else ())
        table.append(entries)
    assert all(len(entries) == 128 for entries in table)
    return table


def check(edges, costs, colors, slots, lookup):
    others = [tuple(e ^ (1 << i) for e in edges if bit(e, i)) for i in range(4)]
    first = lookup(len(others[0]), len(others[1]))
    second = lookup(len(others[2]), len(others[3]))
    hits = [all(e & s for e in edges) for s in range(16)]
    minimal = {s for s in range(16) if hits[s] and
               not any(hits[t] and t & s == t for t in range(s))}
    for s in minimal:
        private_edges(others, s, colors)
    answers = [set() for _ in range(4)]
    for a, b in product(first, second):
        # Exhaust the 8 membership bits and the 7 orientation/activation bits.
        # The same assignment tests all four budgets via the cached counter.
        for r, x in product(colors, range(16)):
            s = decode(others, a + b, r, x)
            for budgets in slots[s]:
                if hits[s]:
                    for k in budgets:
                        answers[k].add(s)

    for k, decoded in enumerate(answers):
        feasible = {s for s in range(16) if hits[s]
                    and sum(c * bit(s, i) for i, c in enumerate(costs)) <= k}
        assert minimal & feasible <= decoded <= feasible, (edges, costs, k, decoded, feasible)
    return len(first) * len(second)


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    cancellation_example()
    colors = [sum(linear(m, x) << i for i, m in enumerate(COLORS)) for x in range(16)]
    assert sorted(colors) == list(range(16))
    cases = list(families())
    assert len(set(cases)) == len(cases) == 168
    count = len(cases) * len(PRICES) * 4
    assert count == 1344
    tables = [(costs, slot_table(costs)) for costs in PRICES]

    def padded(left, right):
        # A vertex has at most three incident edges in a four-element
        # antichain. Keep all four choices, even if restriction merges some.
        assert left <= 3 and right <= 3
        return [(a[:left], b[:right]) for a, b in matrices(3, 3)]

    for label, lookup, builds, expected in (
        ("Exact sizes", matrices, 14, 1010),
        ("Padded", padded, 1, 5376),
    ):
        matrices.cache_clear()
        trials = sum(check(edges, costs, colors, slots, lookup)
                     for costs, slots in tables for edges in cases)
        info = matrices.cache_info()
        assert info.misses == builds and info.hits + info.misses == 672
        assert trials == expected
        print(f"{label} passed {count:,} cases. Lists built {info.misses}, "
              f"reuses {info.hits}, trials {trials:,}.")
    print("Every affordable minimal hitting set appeared. Every decoded answer was feasible.")


if __name__ == "__main__":
    main()
