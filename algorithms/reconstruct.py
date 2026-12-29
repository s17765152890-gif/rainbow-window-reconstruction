# SPDX-License-Identifier: Apache-2.0
"""Invert a first-cover array. Use None for infinity, or 'inf' on the CLI.

Example: python3 -B algorithms/reconstruct.py 3 4 inf inf inf inf --count
Only the standard library is needed. Counts are up to one global renaming.
"""

import argparse
from collections import Counter
import json
from math import factorial


def _frontier(jumps):
    """Return the last failed endpoint for each start and all maximal failures."""
    n = len(jumps) - 1
    if n < 0:
        raise ValueError("need an entry at every cut, including the final cut")
    g, failures = [], []
    for i, x in enumerate(jumps):
        if x is not None and (type(x) is not int or not i < x <= n):
            raise ValueError(f"entry {i} must be inf or an integer in [{i + 1}, {n}]")
        end = n if x is None else x - 1
        if i and end < g[-1]:
            raise ValueError(f"array decreases at cut {i}")
        if end > i and (not i or end > g[-1]):
            failures.append((i, end))
        g.append(end)
    return g, failures


def _peak(n, failures):
    """Maximum point depth and a leftmost witnessing position, if any."""
    diff = [0] * (n + 1)
    for a, b in failures:
        diff[a] += 1
        diff[b] -= 1
    peak = current = 0
    where = None
    for p, change in enumerate(diff):
        current += change
        if current > peak:
            peak, where = current, p
    return peak, where


def _slots(n, h, failures):
    """Boundary copies and real slots after deleting the forced arcs."""
    outgoing = {a for a, _ in failures}
    incoming = {b for _, b in failures}
    left = [0] * h + [x for x in range(1, n + 1) if x not in outgoing]
    right = [y for y in range(n) if y not in incoming] + [n] * h
    return left, right


def _chains(n, k, arcs):
    """Read the chains in order of their first positions."""
    incoming = {y: x for x, y in arcs if y < n}
    result = []
    used = 0
    for y in range(n):
        x = incoming[y]
        result.append(result[x - 1] if x else used)
        used += x == 0
    if used != k:
        raise ArithmeticError("incorrect number of chains")
    return tuple(result)


def _witnesses(n, k, g, failures):
    h = k - 1
    left, right = _slots(n, h, failures)
    if not all(x <= y <= g[x] for x, y in zip(left, right)):
        return ()

    def read(cols):
        return _chains(n, k, failures + list(zip(left, cols)))

    first = read(right)
    for t in range(h, len(left) - h + 1):
        if left[t] <= right[t - 1] and right[t] <= g[left[t - 1]]:
            right[t - 1], right[t] = right[t], right[t - 1]
            return first, read(right)
    return (first,)


def _sweep(n, h, failures):
    """Count classes when the whole interval is positive and k = h+1."""
    starts = {a for a, _ in failures}
    ends = {b for _, b in failures}
    root = '*' * h
    weights = {root: 1}
    for y in range(n):
        suffix = '|' if y + 1 in starts else '*'
        updated = Counter()
        if y in ends:
            # The target is forced. Any unused rows expiring here invalidate it.
            for state, weight in weights.items():
                if state.startswith('|'):
                    updated[state[1:] + suffix] += weight
        else:
            # Rows with the same deadline are distinct. Count every star.
            for state, weight in weights.items():
                for i, token in enumerate(state):
                    if token == '*':
                        updated[state[:i] + state[i + 1:] + suffix] += weight
        weights = updated
        if not weights:
            return 0
    classes, remainder = divmod(weights[root], factorial(h))
    if remainder or len(weights) != 1:
        raise ArithmeticError("unexpected boundary multiplicity")
    return classes


def _restricted_bell(n, h):
    """Number of partitions into at most h blocks, including the empty one."""
    row = [1] + [0] * min(n, h)
    for _ in range(n):
        for q in range(len(row) - 1, 0, -1):
            row[q] = row[q - 1] + q * row[q]
        row[0] = 0
    return sum(row)


def analyse(k, jumps, count=False):
    """Return spectrum, feasibility, rigidity, witnesses and optional count.

    The alphabet range is inclusive. [] denotes an empty range and an upper
    endpoint of None means unbounded. Malformed arrays raise ValueError.
    A structurally valid but impossible array gives a short obstruction.
    """
    if type(k) is not int or k < 2:
        raise ValueError("the ambient alphabet size must be an integer >= 2")
    jumps = tuple(jumps)
    n = len(jumps) - 1
    g, failures = _frontier(jumps)
    depth, p = _peak(n, failures)
    shortest = min(((x - i, i) for i, x in enumerate(jumps) if x is not None),
                   default=None)
    lo = max(2, depth + 1)
    hi = shortest[0] if shortest else None
    sizes = [] if hi is not None and lo > hi else [lo, hi]
    out = {"alphabet_range": sizes, "depth": depth}
    examples = ()
    if hi is not None and hi < k:
        i = shortest[1]
        out["short_positive"] = (i, jumps[i])
    elif depth >= k:
        out["overlap_at"] = p
        out["obstruction"] = [(a, b) for a, b in failures if a <= p < b][:k]
    elif hi is None:
        examples = ((0,) * n,)
        if k > 2 and n > 1:
            examples += ((0,) * (n - 1) + (1,),)
    else:
        examples = _witnesses(n, k, g, failures)
        if not examples:
            raise ArithmeticError("depth and diagonal tests disagree")
    out.update(feasible=bool(examples), rigid=len(examples) == 1, witnesses=examples)
    if count:
        if not examples:
            out["count"] = 0
        elif hi is None:
            out["count"] = _restricted_bell(n, k - 1)
        else:
            out["count"] = _sweep(n, k - 1, failures)
    return out


def main():
    cli = argparse.ArgumentParser(description="Reconstruct words from first-cover endpoints.")
    cli.add_argument("k", type=int, help="fixed alphabet size (at least 2)")
    cli.add_argument("jumps", nargs="+", metavar="END",
                     help="n+1 nondecreasing exclusive ends, final end 'inf'")
    cli.add_argument("--count", action="store_true", help="also count classes exactly")
    args = cli.parse_args()
    try:
        jumps = [None if x.lower() == "inf" else int(x) for x in args.jumps]
        result = analyse(args.k, jumps, args.count)
    except ValueError as error:
        cli.error(str(error))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
