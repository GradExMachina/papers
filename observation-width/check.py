"""Finite checks for ordered binary automaton constructions.

Run with Python 3.10 or later and assertions enabled. No input files are needed.
A word and a menu are bit masks indexed by layer, beginning at bit zero.
"""

from functools import lru_cache
from itertools import combinations, product


# Endpoints have nonnegative names. Other states are local to a layer.
IDLE, CHOICE, MARK, DONE0, DONE1, ACCEPT = range(-6, 0)


def sparse_prefix(emit, edges, binary):
    for i, j in edges:
        emit(('tag', i, j), {IDLE: {0: IDLE, 1: CHOICE}})
        # The ordinary jump has only zeros left in this block.
        emit(('ordinary', i, j), {CHOICE: {0: i if binary else CHOICE, 1: j}})
        if not binary:
            emit(('marked', i, j), {CHOICE: {0: i, 1: MARK}})
            emit(('mark', i, j), {MARK: {1: j}}, target=True)


def stationary_prefix(emit, edges, n, binary, nondeterministic):
    # A trie on fixed-length binary codes. Its leaves are the endpoints.
    digits = range((n-1).bit_length())
    for d in reversed(digits):
        rows = {}
        for v in range(n):
            parent = IDLE if d == len(digits)-1 else v >> (d+1)
            rows.setdefault(parent, {})[(v >> d) & 1] = v >> d
        emit(('code', d), rows)

    def erasers(name):
        for i, j in edges:
            rows = {v: {0: v, 1: v} for v in range(n)}
            rows[i], rows[j] = {0: i}, {1: j}
            emit((name, i, j), rows)

    if not binary:
        # Only the deterministic construction needs a shared target code.
        for d in reversed(digits):
            rows = {}
            for v in range(n):
                label = 0 if v == 1 and not nondeterministic else v
                rows[v] = {(label >> d) & 1: v}
            emit(('label', d), rows, target=True)
        erasers('first')
        for i, j in edges:
            if nondeterministic:
                # The same purchased one sends a diagonal witness to either end.
                emit(('copy', i, j), {0: {0: 0, 1: (i, j)}})
            else:
                emit(('copy', i, j), {0: {0: 0, 1: i}, 1: {0: 1, 1: j}})
    erasers('last')


def machine(n, binary, exact, interleaved):
    """Build labeled arcs, keeping only live states."""
    nondeterministic = interleaved == 'nondeterministic'
    edges = list(combinations(range(n), 2))
    layers = []
    active = {IDLE}

    def emit(axis, changes, target=False):
        nonlocal active
        step = {}
        for s in active:
            arcs = []
            for label, ends in changes.get(s, {0: s}).items():
                if isinstance(ends, int):
                    ends = (ends,)
                arcs.extend((label, t) for t in ends)
            step[s] = arcs
        layers.append((axis, target, step))
        active = {t for row in step.values() for _, t in row}

    if interleaved:
        # Either marker has the same continuations after its target echo.
        emit(('marker',), {IDLE: {0: IDLE, 1: CHOICE}})
        emit(('echo',), {IDLE: {0: IDLE}, CHOICE: {1: IDLE}}, target=True)
    if exact:
        stationary_prefix(emit, edges, n, binary, nondeterministic)
    else:
        sparse_prefix(emit, edges, binary)
    cut = len(layers)

    for v in range(n):
        # If mode zero was declined, the next bit must choose mode one.
        # In the exact-width families endpoint zero has only mode zero.
        options = {1: DONE0} if exact and v == 0 else {0: v, 1: DONE0}
        emit(('indicator', v, 0), {v: options})
        emit(('indicator', v, 1), {v: {1: DONE1}})
    emit(('mode',), {DONE0: {0: ACCEPT}, DONE1: {1: ACCEPT}, IDLE: {}},
         target=True)

    live = {ACCEPT}
    for l in reversed(range(len(layers))):
        axis, target, step = layers[l]
        trimmed = {}
        for s, row in step.items():
            kept = [(bit, t) for bit, t in row if t in live]
            if not nondeterministic:
                assert len(dict(kept)) == len(kept)
            if kept:
                trimmed[s] = kept
        layers[l] = axis, target, trimmed
        live = set(trimmed)
    assert live == {IDLE}
    assert set(layers[cut][2]) == set(range(n))
    assert max(len(row) for _, _, row in layers[:cut]) <= (n if exact else n+2)
    assert max(len(row) for _, _, row in layers[cut:]) <= (n if exact else n+1)
    return layers, cut


def enumerate_words(layers):
    paths = [(IDLE, 0)]
    for l, (_, _, step) in enumerate(layers):
        paths = [(t, w | (bit << l)) for s, w in paths
                 for bit, t in step[s]]
    assert all(s == ACCEPT for s, _ in paths)
    return {w for _, w in paths}


def sparse_words(edges, binary, bit):
    """Generate the sparse language directly from the selected edge and mode."""
    for i, j in edges:
        tag = bit['tag', i, j]
        choices = [(i, tag), (j, tag | bit['ordinary', i, j])]
        if not binary:
            choices.append((j, tag | bit['marked', i, j] | bit['mark', i, j]))
        for vertex, prefix in choices:
            for mode in (0, 1):
                w = prefix | bit['indicator', vertex, mode]
                if mode:
                    w |= bit[('mode',)]
                yield w


def separates(words, targets, menu):
    seen = {}
    for w in words:
        if seen.setdefault(w & menu, w & targets) != w & targets:
            return False
    return True


def required_hits(words, targets):
    """From the accepted language alone, find the minimal probe differences."""
    # A menu must hit every difference between words with distinct targets.
    # Hitting the smaller set also hits every superset.
    masks = {(u ^ v) & ~targets for u, v in combinations(words, 2)
             if (u ^ v) & targets}
    minimal = []
    for mask in sorted(masks, key=int.bit_count):
        if not any(mask & m == m for m in minimal):
            minimal.append(mask)
    return minimal


def paired(layers):
    """Propagate agreement on purchases, keeping only the stronger target flag."""
    @lru_cache(None)
    def advance(l, pairs, bought):
        _, target, step = layers[l]
        out = {}
        for u, v, differs in pairs:
            for a, x in step[u]:
                for b, y in step[v]:
                    if bought and a != b:
                        continue
                    key = min(x, y), max(x, y)
                    # A differing witness dominates all agreeing witnesses
                    # with the same pair of possible continuation states.
                    out[key] = out.get(key, False) or differs or (target and a != b)
        return frozenset((u, v, flag) for (u, v), flag in out.items())

    initial = frozenset([(IDLE, IDLE, False)])

    def summary(menu, through):
        pairs = initial
        for l in range(through):
            pairs = advance(l, pairs, bool(menu & (1 << l)))
        return pairs

    def menus(l=0, pairs=initial, menu=0):
        # Share the recurrence along common prefixes of exhaustive menus.
        if l == len(layers):
            yield menu, (ACCEPT, ACCEPT, True) not in pairs
            return
        yield from menus(l+1, advance(l, pairs, False), menu)
        if not layers[l][1]:
            yield from menus(l+1, advance(l, pairs, True), menu | (1 << l))

    return summary, menus


def prefixes(edges, binary, exact, bit, interleaved):
    # Zero means absent, one means agreeing, two means differing.
    seed = (0, 1) if exact and interleaved != 'nondeterministic' else None
    choices = [range(2 if binary or e == seed else 3) for e in edges]
    for code in product(*choices):
        menu = bit[('marker',)] if interleaved else 0
        for (i, j), value in zip(edges, code):
            if exact:
                # Only a shared agreeing seed must survive the first pass.
                if not binary:
                    if (i, j) != seed and value != 2:
                        menu |= bit['first', i, j]
                    menu |= bit['copy', i, j]
                if value == 0:
                    menu |= bit['last', i, j]
            else:
                menu |= bit['tag', i, j]
                if value != 1:
                    menu |= bit['ordinary', i, j]
                if not binary and value != 2:
                    menu |= bit['marked', i, j]
        yield code, menu
    if interleaved:
        # Skip the marker and all other prefix probes. Two paths can then
        # disagree on the echo and continue with exactly the same word.
        yield None, 0


def suffixes(edges, n, binary, bit, interleaved):
    indicators = sum(bit['indicator', v, b] for v in range(n) for b in (0, 1))
    if interleaved:
        yield None, None, indicators
    for pos, (i, j) in enumerate(edges):
        # Different final target bits expose either kind of live pair.
        yield pos, 1, indicators ^ bit['indicator', i, 0] ^ bit['indicator', j, 1]
        if not binary:
            # Equal final bits leave only the earlier label to distinguish them.
            yield pos, 2, indicators ^ bit['indicator', i, 0] ^ bit['indicator', j, 0]


def check(n, binary, exact, interleaved=None):
    edges = list(combinations(range(n), 2))
    m = len(edges)
    layers, cut = machine(n, binary, exact, interleaved)
    bit = {axis: 1 << l for l, (axis, _, _) in enumerate(layers)}
    targets = sum(bit[axis] for axis, target, _ in layers if target)
    words = enumerate_words(layers)
    if exact:
        digits = (n-1).bit_length()
        assert cut == (digits+m if binary else 2*digits+3*m) + (2 if interleaved else 0)
        assert targets.bit_count() == (1 if binary else digits+1) + bool(interleaved)
        if binary:
            assert len(words) == (2*n-1) * 2**(m-n+1)
    else:
        assert cut == (2*m if binary else 4*m)
        assert targets.bit_count() == (1 if binary else m+1)
        assert words == set(sparse_words(edges, binary, bit))
        assert len(words) == (4 if binary else 6)*m
    assert len(bit) == len(layers) == cut+2*n+1
    summary, menus = paired(layers)

    def test(menu):
        return (ACCEPT, ACCEPT, True) not in summary(menu, len(layers))

    exhaustive = 0
    residuals = {}
    if n <= 3 or (exact and binary):
        hits = required_hits(words, targets)
        for menu, observed in menus():
            assert not menu & targets
            answer = all(menu & mask for mask in hits)
            assert observed == answer
            if interleaved:
                # The traversal visits suffixes in the same order at each
                # prefix. Compare complete residual truth tables as well.
                prefix = menu & ((1 << cut) - 1)
                residuals.setdefault(prefix, bytearray()).append(answer)
                if not menu & bit[('marker',)]:
                    assert not answer
            exhaustive += 1
        assert exhaustive == 2**(len(layers) - targets.bit_count())

    signatures = set()
    tests = list(suffixes(edges, n, binary, bit, interleaved))
    for code, prefix in prefixes(edges, binary, exact, bit, interleaved):
        assert prefix < (1 << cut)
        if code is None:
            assert (0, 0, True) in summary(prefix, cut)
        else:
            expected = {(v, v, False) for v in range(n)}
            expected.update((i, j, value == 2) for (i, j), value in zip(edges, code)
                            if value)
            assert summary(prefix, cut) == expected
        signature = []
        for pos, threshold, suffix in tests:
            assert suffix % (1 << cut) == 0
            menu = prefix | suffix
            assert not menu & targets
            collision = not separates(words, targets, menu)
            assert collision == (code is None or (pos is not None and code[pos] >= threshold))
            assert test(menu) == (not collision)
            signature.append(collision)
        signatures.add(tuple(signature))
    shared_seed = exact and interleaved != 'nondeterministic'
    expected_count = 2**m if binary else (2*3**(m-1) if shared_seed else 3**m)
    if interleaved:
        expected_count += 1
        assert all(len(row) == 2**(2*n) for row in residuals.values())
        assert len({bytes(row) for row in residuals.values()}) == expected_count
    assert len(signatures) == expected_count
    width = max(len(row) for _, _, row in layers)
    if exact:
        assert width == n
    family = ('exact-' if exact else 'sparse-') + ('binary' if binary else 'general')
    if interleaved:
        family = 'interleaved-' + interleaved
    print(family, n, len(layers), width, len(words), len(signatures),
          len(signatures)*len(tests), exhaustive)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    print('family n axes width words signatures coded_tests exhaustive_menus')
    for exact in (False, True):
        for binary in (False, True):
            for n in range(2, 4 if exact and not binary else 5):
                check(n, binary, exact)
    for kind in ('deterministic', 'nondeterministic'):
        for n in (2, 3):
            check(n, binary=False, exact=True, interleaved=kind)
