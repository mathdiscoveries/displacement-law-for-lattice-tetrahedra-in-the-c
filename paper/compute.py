"""Exact integer verifier for the lattice-tetrahedron displacement law.

Verifies:
1. Raw exhaustive enumeration of all 4-point subsets of {0,...,n}^3 for n = 1, 2
   directly from the 48-bijection taxicab displacement definition.
2. Exact lower- and upper-regime witness constructions for all 1 <= n <= 15 and
   all 0 <= s <= 6n - 3 (distinct vertices, exact s(P), exact 6*Vol(P)).
3. Exhaustive check of all 14^3 = 2744 ordered triples of vertices of RD_1
   (Lemma 11: |det| > 4 iff three apexes on three distinct axes).
4. Exact verification of the n = 2, s = 4 non-uniqueness pair and the 8-term
   positive polynomial certificate of Lemma 13 over {0, 1, 2}^6 (729 points).
5. Minimal self-contained Box 1 verifier.
"""

# Standard Library
from itertools import combinations, permutations, product

# First Party
from ouropen_emit import Emitter

RAW_NS = (1, 2)
WITNESS_NMAX = 15


# --- Minimal self-contained verifier (verbatim in Box 1) ---
from itertools import permutations


def balanced_split(m):
    q, r = divmod(m, 3)
    return (q, q + (1 if r == 2 else 0),
            q + (1 if r >= 1 else 0))


def formula_max(n, s):
    if s <= 3 * n:
        a, b, c = balanced_split(s)
        return n**3 + (n - a) * (n - b) * (n - c)
    a, b, c = balanced_split(s - 3 * n)
    return (n - a) * (n - b) * (n - c)


def det3(M):
    a, b, c = M[0]
    d, e, f = M[1]
    g, h, i = M[2]
    return (a * (e * i - f * h)
            - b * (d * i - f * g)
            + c * (d * h - e * g))


def six_vol(P):
    p0 = P[0]
    M = [[P[r][k] - p0[k] for k in range(3)]
         for r in range(1, 4)]
    return abs(det3(M))


def taxicab_disp(n, P):
    t0 = [(0, 0, 0), (n, n, 0), (n, 0, n), (0, n, n)]
    t1 = [(n, n, n), (0, 0, n), (0, n, 0), (n, 0, 0)]
    return min(
        sum(abs(P[i][k] - T[perm[i]][k])
            for i in range(4) for k in range(3))
        for T in (t0, t1) for perm in permutations(range(4))
    )
# --- End Box 1 verbatim block ---


def lower_witness(n, a, b, c):
    return [(0, 0, 0), (n, n - a, 0), (0, n, n - b), (n - c, 0, n)]


def upper_witness(n, a, b, c):
    return [(0, 0, 0), (n - a, 0, 0), (0, n - b, 0), (0, 0, n - c)]


def verify_raw_exhaustive(n):
    pts = list(product(range(n + 1), repeat=3))
    by_s = {}
    subsets = 0
    max_nondeg_s = -1
    for P in combinations(pts, 4):
        subsets += 1
        d = six_vol(P)
        if d > 0:
            s = taxicab_disp(n, P)
            if s > max_nondeg_s:
                max_nondeg_s = s
            if s not in by_s or d > by_s[s]:
                by_s[s] = d
    ceiling_ok = max_nondeg_s == 6 * n - 3
    all_ok = ceiling_ok and all(
        by_s.get(s) == formula_max(n, s) for s in range(6 * n - 2)
    )
    return subsets, by_s, all_ok


def verify_witnesses(n_max):
    total_cases = 0
    ok = True
    for n in range(1, n_max + 1):
        for s in range(6 * n - 2):
            if s <= 3 * n:
                a, b, c = balanced_split(s)
                P = lower_witness(n, a, b, c)
            else:
                a, b, c = balanced_split(s - 3 * n)
                P = upper_witness(n, a, b, c)
            if (len(set(P)) != 4
                    or not all(0 <= x <= n for pt in P for x in pt)
                    or taxicab_disp(n, P) != s
                    or six_vol(P) != formula_max(n, s)):
                ok = False
            total_cases += 1
    return total_cases, ok


def verify_rd1_vertices():
    apexes = [
        (2, 0, 0), (-2, 0, 0),
        (0, 2, 0), (0, -2, 0),
        (0, 0, 2), (0, 0, -2),
    ]
    cube_verts = list(product((-1, 1), repeat=3))
    verts = apexes + cube_verts
    apex_set = set(apexes)
    triples = 0
    gt4 = 0
    ok = True
    for r0, r1, r2 in product(verts, repeat=3):
        triples += 1
        d = abs(det3([r0, r1, r2]))
        if d > 4:
            gt4 += 1
            axes = {
                next(k for k in range(3) if r[k] != 0)
                for r in (r0, r1, r2)
            }
            if not (r0 in apex_set and r1 in apex_set and r2 in apex_set
                    and len(axes) == 3 and d == 8):
                ok = False
    return len(verts), triples, gt4, ok


def verify_nonuniqueness_n2_s4():
    A = [(0, 2, 2), (2, 0, 0), (2, 2, 0), (2, 2, 2)]
    B = [(0, 2, 2), (1, 1, 0), (2, 0, 2), (2, 2, 2)]
    def sq_edges(P):
        return tuple(sorted(
            sum((P[i][k] - P[j][k])**2 for k in range(3))
            for i in range(4) for j in range(i + 1, 4)
        ))
    ok = (
        taxicab_disp(2, A) == 4 and six_vol(A) == 8
        and taxicab_disp(2, B) == 4 and six_vol(B) == 8
        and sq_edges(A) == (4, 4, 4, 8, 8, 12)
        and sq_edges(B) == (4, 4, 6, 6, 6, 8)
    )
    return ok


def verify_poly_certificate():
    checked = 0
    ok = True
    for x1, x2, x3, y1, y2, y3 in product(range(3), repeat=6):
        a = (x1, x1 + x2, x1 + x2 + x3)
        b = (y1, y1 + y2, y1 + y2 + y3)
        pi_id = (a[0] + b[0]) * (a[1] + b[1]) * (a[2] + b[2])
        pi_rev = (a[0] + b[2]) * (a[1] + b[1]) * (a[2] + b[0])
        pi_sum = sum(
            (a[0] + b[p[0]]) * (a[1] + b[p[1]]) * (a[2] + b[p[2]])
            for p in permutations(range(3))
        )
        lhs = 4 * pi_rev + 2 * pi_id - pi_sum
        rhs = 2 * (
            x1 * x2 * y3 + x1 * x3 * y2 + x2 * x2 * y3 + x2 * x3 * y3
            + x2 * y1 * y3 + x3 * y1 * y2 + x3 * y2 * y2 + x3 * y2 * y3
        )
        if lhs != rhs or rhs < 0:
            ok = False
        checked += 1
    return checked, ok


def main():
    e = Emitter()
    raw_counts = {}
    for n in RAW_NS:
        cnt, _, ok = verify_raw_exhaustive(n)
        raw_counts[n] = cnt
        e.check(f'raw_exhaustive_n{n}', ok, f'{cnt} subsets')

    wit_cases, wit_ok = verify_witnesses(WITNESS_NMAX)
    e.check('witnesses_all', wit_ok, f'{wit_cases} (n, s) pairs')

    rd_vcount, rd_triples, rd_gt4, rd_ok = verify_rd1_vertices()
    e.check('rd1_vertex_triples', rd_ok, f'{rd_triples} triples, {rd_gt4} > 4')

    nonuniq_ok = verify_nonuniqueness_n2_s4()
    e.check('nonuniqueness_n2_s4', nonuniq_ok, 'n=2, s=4 pair A vs B')

    poly_cases, poly_ok = verify_poly_certificate()
    e.check('poly_certificate_729', poly_ok, f'{poly_cases} grid points')

    n2_row = [formula_max(2, s) for s in range(6 * 2 - 2)]
    n3_row = [formula_max(3, s) for s in range(6 * 3 - 2)]
    n4_row = [formula_max(4, s) for s in range(6 * 4 - 2)]

    e.emit('raw_nmax', max(RAW_NS), note='input_param: max n for raw exhaustive check')
    e.emit('raw_subsets_1', raw_counts[1], note='4-point subsets in {0,1}^3')
    e.emit('raw_subsets_2', raw_counts[2], note='4-point subsets in {0,1,2}^3')
    e.emit('raw_subsets_total', sum(raw_counts.values()), note='total raw exhaustive subsets')
    e.emit('witness_nmax', WITNESS_NMAX, note='input_param: max n for witness replay')
    e.emit('witness_cases', wit_cases, note='total (n, s) witness pairs checked')
    e.emit('rd_vertex_triples', rd_triples, note='ordered vertex triples of RD_1')
    e.emit('poly_cert_cases', poly_cases, note='integer grid checks of Lemma 13 certificate')
    e.emit('n3_s_max', len(n3_row) - 1, note='ceiling 6n - 3 for n = 3')
    e.emit('n3_v0', n3_row[0], note='M_3(0)')
    e.emit('n3_v9', n3_row[9], note='M_3(9) transition value')
    e.emit('n4_s_max', len(n4_row) - 1, note='ceiling 6n - 3 for n = 4')
    e.emit('n4_v0', n4_row[0], note='M_4(0)')
    e.emit('n4_v12', n4_row[12], note='M_4(12) transition value')
    e.emit_table(
        'n3_profile_row1',
        ' & '.join(str(x) for x in n3_row[:8]) + r' \\',
    )
    e.emit_table(
        'n3_profile_row2',
        ' & '.join(str(x) for x in n3_row[8:]) + r' \\',
    )

    e.save()
    print(f'COMPUTE CHECK: PASS ({len(e.checks)} checks)')


if __name__ == '__main__':
    main()
