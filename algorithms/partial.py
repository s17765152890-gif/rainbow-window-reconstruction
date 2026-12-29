# SPDX-License-Identifier: Apache-2.0
"""Construct a word from positive and negative interval observations.

Positions are zero-based. solve(n, k, yes, no) accepts iterables of pairs
(a, b) with 0 <= a < b <= n. An empty list means no tests of that kind.
Only the standard library is needed.
"""

from bisect import bisect_left, bisect_right
from collections import deque


def maximal(intervals):
    """Remove duplicates and all intervals contained in larger ones."""
    result = []
    for a, b in sorted(set(intervals), key=lambda z: (z[0], -z[1])):
        if not result or result[-1][1] < b:
            result.append((a, b))
    return tuple(result)


def from_maximal(n, k, bad):
    """Construct a word from the maximal failures of length at least k.

    All intervals are half-open and zero-based. Return None at depth >= k.
    Only the constructor uses one-based positions, with an extra position 0.
    """
    if type(n) is not int or type(k) is not int or n < 0 or k < 2:
        raise ValueError('Expected n >= 0 and k >= 2')
    if k > n:
        if tuple(bad):
            raise ValueError("No long failure exists for k > n")
        return (0,) * n
    release = {}
    previous = -1
    for a, b in bad:
        if not (0 <= a <= b - k and b <= n and previous < b):
            raise ValueError('Expected an ordered antichain of long intervals')
        if release and a <= next(reversed(release)):
            raise ValueError('Left endpoints must be strictly increasing')
        release[a] = b + 1
        previous = b
    letters = deque(range(k))
    incoming = {}
    word = []
    for p in range(n + 1):
        if p in incoming:
            x = incoming.pop(p)
        elif letters:
            x = letters.popleft()
        else:
            return None
        if p in release:
            incoming[release[p]] = x
        else:
            letters.append(x)
        if p:
            word.append(x)
    return tuple(word)


def solve(n, k, yes, no):
    """Realize a partial record, or return None if no word can realize it."""
    yes, no = tuple(yes), tuple(no)
    if (type(n) is not int or type(k) is not int or n < 0 or k < 2
            or any(type(a) is not int or type(b) is not int or not (0 <= a < b <= n)
                   for a, b in yes + no)):
        raise ValueError('Invalid alphabet size, horizon or observation')
    if any(b - a < k for a, b in yes):
        return None
    failed = maximal((a, b) for a, b in no if b - a >= k)
    t = len(failed)
    if not t:
        return from_maximal(n, k, ())
    left, right = zip(*failed)
    # Arc from i to j of weight z means c[j] <= c[i] + z.
    arcs = [(i + 1, i, 0) for i in range(t - 1)]
    for a, b in yes:
        i = bisect_right(left, a) - 1
        j = bisect_left(right, b)
        if i < 0 or j == t:
            continue
        if i >= j:
            return None
        arcs.append((j, i, -1))
    for i, r in enumerate(right):
        j = bisect_left(left, r) - 1
        if j > i:
            arcs.append((i, j, k - 2))
    # Bellman--Ford from an implicit source with zero arcs to all vertices.
    c = [0] * t
    for _ in range(t):
        changed = False
        for i, j, z in arcs:
            if c[j] > c[i] + z:
                c[j] = c[i] + z
                changed = True
        if not changed:
            break
    else:
        return None
    hulls = []
    start = 0
    for j in range(t):
        if j == t - 1 or c[j] != c[j + 1]:
            hulls.append((left[start], right[j]))
            start = j + 1
    return from_maximal(n, k, hulls)
