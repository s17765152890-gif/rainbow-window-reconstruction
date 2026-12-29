# SPDX-License-Identifier: Apache-2.0
"""Finite regression checks against direct enumeration. This is not a proof."""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import factorial
from platform import python_version

from partial import from_maximal, solve
from reconstruct import analyse, _sweep, _witnesses


def partitions(n, word=(), used=0):
    """Each equality partition occurs exactly once, in order of first use."""
    if len(word) == n:
        yield word, used
        return
    for x in range(used + 1):
        yield from partitions(n, word + (x,), max(used, x + 1))


def direct(word, k):
    """Read first-cover endpoints by inspecting substrings, with no arc code."""
    n = len(word)
    return tuple(next((j for j in range(i + 1, n + 1)
                       if len(set(word[i:j])) == k), None) for i in range(n + 1))


def brute_counts(n, totals):
    """For each partition, larger ambient alphabets give no positive test."""
    sizes = range(2, max(2, n + 1) + 1)
    result = {k: Counter() for k in sizes}
    unused = (None,) * (n + 1)
    for word, q in partitions(n):
        totals['partitions'] += 1
        if q >= 2:
            result[q][direct(word, q)] += 1
        for k in range(max(2, q + 1), sizes.stop):
            result[k][unused] += 1
    return result


def arrays(n, prefix=(), floor=1):
    """Every nondecreasing raw array. Also include jumps of length one."""
    i = len(prefix)
    yield prefix + (None,) * (n + 1 - i)
    for j in range(max(i + 1, floor), n + 1):
        yield from arrays(n, prefix + (j,), j)


def maximal_by_extension(a):
    """Check both one-letter extensions of every failed nonempty interval."""
    n = len(a) - 1

    def yes(i, j):
        return a[i] is not None and a[i] <= j

    return [(i, j) for i in range(n) for j in range(i + 1, n + 1)
            if not yes(i, j) and (i == 0 or yes(i - 1, j))
            and (j == n or yes(i, j + 1))]


def permanent(n, k, failures):
    """Independent bit-subset DP with labelled copies at BOTH boundaries."""
    left = [0] * k + list(range(1, n + 1))
    right = list(range(n)) + [n] * k
    for a, b in failures:
        left.remove(a)
        right.remove(b)
    rows = [sum(1 << j for j, y in enumerate(right)
                if any(a <= x <= y <= b for a, b in failures)) for x in left]
    rows.sort(key=int.bit_count)

    @lru_cache(None)
    def visit(used):
        i = used.bit_count()
        if i == len(rows):
            return 1
        free = rows[i] & ~used
        total = 0
        while free:
            bit = free & -free
            total += visit(used | bit)
            free ^= bit
        return total

    value = visit(0)
    visit.cache_clear()
    return value


def complete(n, counts, totals):
    seen = Counter()
    for a in arrays(n):
        totals['arrays'] += 1
        feasible = [k for k in counts if counts[k][a]]
        if a[0] is None:
            bounds = [2, None]
        elif feasible:
            bounds = [min(feasible), max(feasible)]
            assert feasible == list(range(bounds[0], bounds[1] + 1))
        else:
            bounds = []
        failures = maximal_by_extension(a)
        g = [n if x is None else x - 1 for x in a]
        d = max((sum(i <= p < j for i, j in failures) for p in range(n)), default=0)
        shortest = min((x - i for i, x in enumerate(a) if x is not None), default=n + 2)
        for k, table in counts.items():
            target = table[a]
            got = analyse(k, a, count=True)
            totals['array-size pairs'] += 1
            assert (got['depth'], got['alphabet_range']) == (d, bounds), (k, a, got)
            assert got['feasible'] == bool(target) and got['rigid'] == (target == 1)
            assert got['count'] == target, (k, a, got, target)
            words = got['witnesses']
            assert len(words) == len(set(words)) == min(target, 2)
            for w in words:
                assert len(w) == n and direct(w, k) == a
                assert all(x in range(k) and x <= 1 + max(w[:i], default=-1)
                           for i, x in enumerate(w))
            if target:
                seen[k] += 1
                totals['feasible pairs'] += 1
                totals['rigid pairs'] += target == 1
            if shortest < k:
                i, j = got['short_positive']
                assert a[i] == j and j - i < k
                continue
            if not target:
                p = got['overlap_at']
                bad = got['obstruction']
                assert len(set(bad)) == k and all(i <= p < j and (i, j) in failures
                                                 for i, j in bad)
            long = [(i, j) for i, j in failures if j - i >= k]
            witness = from_maximal(n, k, long)
            assert (witness is not None) == bool(target)
            if witness is not None:
                assert direct(witness, k) == a
            if a[0] is not None:
                assert _sweep(n, k - 1, failures) == target
                assert _witnesses(n, k, g, failures) == words
                assert permanent(n, k, failures) == factorial(k - 1) ** 2 * target
                totals['permanents'] += 1
    assert all(seen[k] == len(table) for k, table in counts.items())


def fixed_width(n, counts, totals):
    for k, table in counts.items():
        for m in range(1, n + 1):
            starts = range(n - m + 1)
            possible = {tuple(a[i] is not None and a[i] <= i + m for i in starts)
                        for a in table}
            for flags in product((False, True), repeat=len(starts)):
                if m < k:
                    valid = not any(flags)
                else:
                    bits = ''.join('1' if x else '0' for x in flags)
                    valid = all(('1' + bits[i:i + m]).count('10') < k for i in starts)
                assert valid == (flags in possible), (n, k, m, flags)
                totals['fixed-width profiles'] += 1


def partial(n, counts, totals):
    for k, table in counts.items():
        if k > 5 or n > k + 3:
            continue
        tests = [(i, j) for i in range(n) for j in range(i + k, n + 1)]
        possible = {sum(1 << t for t, (i, j) in enumerate(tests)
                        if a[i] is not None and a[i] <= j) for a in table}
        for values in product((0, 1, 2), repeat=len(tests)):
            yes = [z for z, v in zip(tests, values) if v == 1]
            no = [z for z, v in zip(tests, values) if v == 2]
            positive = sum(1 << t for t, v in enumerate(values) if v == 1)
            specified = sum(1 << t for t, v in enumerate(values) if v)
            feasible = any(bits & specified == positive for bits in possible)
            w = solve(n, k, yes, no)
            assert (w is not None) == feasible, (n, k, yes, no)
            if w is not None:
                assert len(w) == n and all(0 <= x < k for x in w)
                assert all(len(set(w[i:j])) == k for i, j in yes)
                assert all(len(set(w[i:j])) < k for i, j in no)
            totals['partial records'] += 1
        for z in tests:
            assert solve(n, k, [z], [z]) is None
        if n:
            assert solve(n, k, [(0, 1)], []) is None
            assert solve(n, k, [], [(0, 1)]) is not None


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    print("Python", python_version(), "standard library")
    for k, a in [(1, [None]), (3, []), (2, [1]), (2, [None, 2, None]),
                 (2, [0, None]), (3, [3, 2, None, None]), (2, [True, None])]:
        try:
            analyse(k, a)
        except ValueError:
            continue
        raise AssertionError((k, a))
    totals = Counter()
    for n in range(11):
        counts = brute_counts(n, totals)
        complete(n, counts, totals)
        fixed_width(n, counts, totals)
        partial(n, counts, totals)
        print(f"n={n} passed", flush=True)
    for name in sorted(totals):
        print(name, totals[name])
    print("PASS")


if __name__ == "__main__":
    main()
