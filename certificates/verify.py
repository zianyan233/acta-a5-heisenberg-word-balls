#!/usr/bin/env python3
"""Exact finite regression certificate for the Acta A.5 word-coset construction.

Python 3 standard library only. No floats, search beyond the declared finite
domains, or access to files/network. This checks algebra and selected-color
distances on finite instances, not the theorem or any Lean declaration.
"""
from collections import deque
from itertools import product
from math import isqrt

ZERO = (0, 0, 0)
GEN = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0))
M = 512 * 512
MAX_SCALE = 34
SMALL_RADIUS = 3


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def mul(g, h):
    a, b, m = g
    x, y, z = h
    return a + x, b + y, m + z - b * x


def inv(g):
    a, b, m = g
    return -a, -b, -m - b * a


def rel(g, h):
    return mul(inv(g), h)


def chart2(g):
    """Paper symmetric chart with the central coordinate doubled."""
    a, b, m = g
    return a, b, 2 * m + a * b


def mul_paper2(g, h):
    a, b, z = g
    x, y, w = h
    return a + x, b + y, z + w + a * y - b * x


def width(i):
    return 1 << max(i - 7, 0)


def color(idx):
    return tuple(x % M for x in idx)


def dilate(h, idx):
    a, b, m = idx
    return h * a, h * b, h * h * m


def rounded_index(h, g):
    a, b, m = g
    r, s = a // h, b // h
    shear = m + h * s * (a - h * r)
    return r, s, shear // (h * h)


def center_color(h, g):
    """None off the dilated grid; otherwise the exact residue color."""
    a, b, m = g
    r, ra = divmod(a, h)
    s, rb = divmod(b, h)
    t, rm = divmod(m, h * h)
    return None if ra or rb or rm else color((r, s, t))


def invert_runs(word):
    return tuple((k ^ 1, n) for k, n in reversed(word))


def comm_runs(a, b):
    return a + b + invert_runs(a) + invert_runs(b)


def word_len(word):
    return sum(n for _, n in word)


def word_point(word):
    g = ZERO
    for k, n in word:
        require(0 <= k < 4 and n >= 0, ("invalid run", k, n))
        a, b, _ = GEN[k]
        g = mul(g, (n * a, n * b, 0))
    return g


def box_runs(h, p):
    a, b, m = p
    require(0 <= a < h and 0 <= b < h and 0 <= m < h * h,
            ("not a box point", h, p))
    q, s = divmod(m, h)
    return ((0, a), (2, b)) + comm_runs(((0, h),), ((2, q),)) + \
        comm_runs(((0, s),), ((2, 1),))


def word_lower(p):
    a, b, m = p
    z = abs(m)
    r = isqrt(z)
    return max(abs(a), abs(b), r + (r * r < z))


def word_ball(radius):
    """Full BFS in the prescribed four-letter right Cayley graph."""
    by_distance = {ZERO: 0}
    q = deque((ZERO,))
    while q:
        g = q.popleft()
        d = by_distance[g]
        if d == radius:
            continue
        for letter in GEN:
            dest = mul(g, letter)
            if dest not in by_distance:
                by_distance[dest] = d + 1
                q.append(dest)
    return by_distance


def nearest(x, h, target, ordered_ball, cap):
    """Exact infinite-coset distance if a candidate occurs by cap.

    The search is over all relative points up to cap in order of *true* word
    length. Existence inside cap is verified, so points outside cannot
    improve the answer. Membership uses the whole congruence color.
    """
    for move, d in ordered_ball:
        if d > cap:
            break
        if center_color(h, mul(x, move)) == target:
            return d
    raise AssertionError(("unverified search cap", x, h, target, cap))


def check_charts():
    # Mixed signs, central signs and all four generator products.
    grid = list(product((-2, 0, 3), repeat=3))
    count = 0
    for g in grid:
        x, y, z = chart2(g)
        require(chart2(inv(g)) == (-x, -y, -z), ("chart inverse", g))
        require(rel(g, g) == ZERO, ("inverse in group", g))
        for p in GEN + ((-3, 5, -6), (2, -1, 7)):
            require(chart2(mul(g, p)) == mul_paper2(chart2(g), chart2(p)),
                    ("chart product", g, p))
            count += 1
    return count


def check_round_and_sep():
    rounds = 0
    separations = 0
    for i in range(MAX_SCALE + 1):
        u, h = 1 << i, width(i)
        grid = (-2 * h - 1, -h, -1, 0, h - 1, h + 1, 2 * h + 1)
        for g in product(grid, repeat=3):
            idx = rounded_index(h, g)
            c = dilate(h, idx)
            a, b, m = g
            r, s, _ = idx
            residual = rel(c, g)
            direct = (a % h, b % h, (m + h * s * (a - h * r)) % (h * h))
            require(residual == direct, ("sheared residues", i, g))
            word = box_runs(h, residual)
            length = word_len(word)
            require(word_point(word) == residual and length <= 8 * h,
                    ("short box word", i, g))
            require((h == 1 and c == g) or 16 * length <= u,
                    ("near bound", i, g))
            require(center_color(h, c) == color(idx), ("round color", i, g))
            rounds += 1
        for a, b, m in product((-2, 0, 3), repeat=3):
            idx = (a, b, m)
            c = dilate(h, idx)
            for da, db, dm in ((M, 0, 0), (0, -M, 0), (0, 0, M),
                               (-M, M, -M)):
                other = (a + da, b + db, m + dm)
                p = dilate(h, other)
                require(c != p and center_color(h, p) == center_color(h, c),
                        ("distinct same color", i, idx, other))
                require(word_lower(rel(c, p)) >= 4 * u,
                        ("separated color", i, idx, other))
                separations += 1
    return rounds, separations


def check_exact_small_pairs():
    n = SMALL_RADIUS
    full = word_ball(2 * n)
    ordered = sorted(full.items(), key=lambda cell: cell[1])
    ball = [g for g, d in full.items() if d <= n]
    for v, d in full.items():
        require(word_lower(v) <= d, ("word-coordinate lower bound", v, d))
    pair_count = 0
    for g in ball:
        for p in ball:
            rho = full[rel(g, p)]
            if rho == 0:
                require(g == p, ("zero metric", g, p))
                continue
            i = rho.bit_length() - 1
            u, h = 1 << i, width(i)
            require(u <= rho < 2 * u and u <= 2 * n, ("scale range", rho, u))
            c = dilate(h, rounded_index(h, g))
            require(c == g, ("small-scale cap premise", i, g))
            tag = center_color(h, c)
            require(tag is not None, ("center membership", i, g))
            # c == g makes rho an exact common cap for these two minima.
            a = nearest(g, h, tag, ordered, rho)
            b = nearest(p, h, tag, ordered, rho)
            require(16 * a <= u and 15 * u <= 16 * b,
                    ("selected-color witness", g, p, a, b, u))
            require(rho <= 4 * (b - a) <= 4 * rho,
                    ("selected coordinate", g, p, rho, a, b))
            pair_count += 1
    require(pair_count == len(ball) * (len(ball) - 1), "pair count")
    return len(ball), len(full), pair_count


def main():
    charts = check_charts()
    rounds, sep = check_round_and_sep()
    inner, outer, pairs = check_exact_small_pairs()
    print("PASS: exact finite word/coset certificate")
    print(f"chart products: {charts}; near boxes: {rounds}; same-color pairs: {sep}")
    print(f"B_{SMALL_RADIUS} points: {inner}; B_{2 * SMALL_RADIUS} points: {outer}; "
          f"distinct ordered pairs checked: {pairs}")


if __name__ == "__main__":
    main()
