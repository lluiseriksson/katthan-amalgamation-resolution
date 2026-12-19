import json
from math import comb
from pathlib import Path
import sympy as sp
from sympy.matrices.normalforms import invariant_factors


def lcm_lattice_from_gens(gens):
    L = {0}
    for g in gens:
        L = L | {x | g for x in L}
    return frozenset(L)


def get_covers(L, x):
    above = [y for y in L if y != x and (x & y) == x]
    return [y for y in above if not any(z != y and (z & y) == z for z in above)]


def meet_irreducibles(L):
    Llist = sorted(L)
    top = max(Llist)
    return [x for x in Llist if x != top and len(get_covers(Llist, x)) == 1]


def get_atoms(L):
    Llist = sorted(L)
    bot = min(Llist)
    return [
        x for x in Llist
        if x != bot and not any(y != bot and y != x and (y & x) == y for y in Llist)
    ]


def meet_in(L, x, y):
    lb = [z for z in L if (z & x) == z and (z & y) == z]
    mx = [z for z in lb if not any(w != z and (z & w) == z for w in lb)]
    assert len(mx) == 1
    return mx[0]


def join_in(L, x, y):
    ub = [z for z in L if (x & z) == x and (y & z) == y]
    mn = [z for z in ub if not any(w != z and (w & z) == w for w in ub)]
    assert len(mn) == 1
    return mn[0]


def assert_lattice(L, label):
    Llist = list(L)
    bot = min(Llist)
    top = max(Llist)
    for x in Llist:
        assert (bot & x) == bot and (x & top) == x, f"{label}: bounds fail"
    for x in Llist:
        for y in Llist:
            meet_in(Llist, x, y)
            join_in(Llist, x, y)


def assert_atomistic(L, label):
    Llist = sorted(L)
    bot = min(Llist)
    atoms = get_atoms(Llist)
    for x in Llist:
        if x == bot:
            continue
        sub = [a for a in atoms if (a & x) == a]
        assert sub, f"{label}: no atoms below {x}"
        above = [y for y in Llist if all((a & y) == a for a in sub)]
        mins = [y for y in above if not any(z != y and (z & y) == z for z in above)]
        assert len(mins) == 1 and mins[0] == x, f"{label}: not atomistic at {x}"


def is_atomistic_bool(L):
    Llist = sorted(L)
    bot = min(Llist)
    atoms = get_atoms(Llist)
    for x in Llist:
        if x == bot:
            continue
        sub = [a for a in atoms if (a & x) == a]
        if not sub:
            return False
        above = [y for y in Llist if all((a & y) == a for a in sub)]
        mins = [y for y in above if not any(z != y and (z & y) == z for z in above)]
        if len(mins) != 1 or mins[0] != x:
            return False
    return True


def assert_bounded_sublattice(L1, L2, label):
    assert L2 <= L1, f"{label}: not subset"
    assert min(L1) == min(L2) and max(L1) == max(L2), f"{label}: not bounded"
    for x in L2:
        for y in L2:
            assert meet_in(L1, x, y) == meet_in(L2, x, y) in L2, f"{label}: meet fail"
            assert join_in(L1, x, y) == join_in(L2, x, y) in L2, f"{label}: join fail"


def assert_amalgamation(L1, L2, LA, shift_bit, label):
    expected = frozenset(L1 | {x | shift_bit for x in L2})
    assert all((x & shift_bit) == 0 for x in L1), f"{label}: shift collision"
    assert LA == expected, f"{label}: amalgamation set mismatch"
    assert len(LA) == len(L1) + len(L2), f"{label}: cardinality mismatch"
    for a in L1:
        for b in L2:
            assert ((a & (b | shift_bit)) == a) == ((a & b) == a)
            assert (((b | shift_bit) & a) == (b | shift_bit)) is False
    for a in L2:
        for b in L2:
            assert (((a | shift_bit) & (b | shift_bit)) == (a | shift_bit)) == ((a & b) == a)


def assert_canonical_realization(L, entry, label):
    M = meet_irreducibles(L)
    A = get_atoms(L)
    n = len(M)
    assert M == entry['M'], f"{label}: M mismatch"
    assert A == entry['A'], f"{label}: A mismatch"
    assert n == entry['n'], f"{label}: n mismatch"
    gens = [sum((1 << i) for i, e in enumerate(M) if (a & e) != a) for a in A]
    assert gens == entry['gens'], f"{label}: gens mismatch"
    L_lcm = lcm_lattice_from_gens(gens)
    phi = {x: sum((1 << i) for i, e in enumerate(M) if (x & e) != x) for x in L}
    if is_atomistic_bool(L):
        assert set(phi.values()) == L_lcm and len(set(phi.values())) == len(L)
        for x in L:
            for y in L:
                assert ((x & y) == x) == ((phi[x] & phi[y]) == phi[x])
    else:
        # Non-atomistic lattice: L_lcm is isomorphic to the atomistic sublattice L^Atom
        assert label == 'L2_base'
        assert len(L_lcm) == 4 and sorted(L_lcm) == [0, 1, 4, 5]
        assert len(set(phi.values())) == len(L)
        for x in L:
            for y in L:
                assert ((x & y) == x) == ((phi[x] & phi[y]) == phi[x])
    delta = [f for f in range(1 << n) if all((g & f) != g for g in gens)]
    assert delta == entry['delta'], f"{label}: delta mismatch"
    dset = set(delta)
    s = entry['s']
    covered = set()
    for a, b in entry['partition']:
        assert (a & b) == a, f"{label}: invalid interval"
        assert b in dset, f"{label}: top not in delta"
        assert b.bit_count() >= s, f"{label}: top too small"
        diff = b ^ a
        t = diff
        while True:
            face = a | t
            assert face not in covered, f"{label}: overlap at {face}"
            covered.add(face)
            if t == 0:
                break
            t = (t - 1) & diff
    assert covered == dset, f"{label}: incomplete cover"
    fvec = [sum(1 for f in delta if f.bit_count() == k) for k in range(n + 1)]
    pvec = [0] * (n + 1)
    for a, b in entry['partition']:
        da = a.bit_count()
        db = b.bit_count()
        for k in range(da, db + 1):
            pvec[k] += comb(db - da, k - da)
    assert fvec == pvec, f"{label}: f-vector mismatch {fvec} vs {pvec}"
    return fvec


def verify_la_ab_obstruction(delta):
    dset = set(delta)
    facets = [f for f in delta if not any(f != g and (f & g) == f for g in dset)]

    def sup_facets(face):
        return sorted(b for b in facets if (face & b) == face and b.bit_count() >= 5)

    b_big = (1 << 2) | (1 << 4) | (1 << 5) | (1 << 6) | (1 << 7)
    g0 = (1 << 0) | (1 << 1) | (1 << 3) | (1 << 4) | (1 << 6)
    g1 = (1 << 0) | (1 << 2) | (1 << 3) | (1 << 4) | (1 << 6)
    g2 = (1 << 1) | (1 << 2) | (1 << 3) | (1 << 4) | (1 << 6)
    f_456 = (1 << 4) | (1 << 5) | (1 << 6)
    f_467 = (1 << 4) | (1 << 6) | (1 << 7)
    f_0246 = (1 << 0) | (1 << 2) | (1 << 4) | (1 << 6)
    f_146 = (1 << 1) | (1 << 4) | (1 << 6)
    f_346 = (1 << 3) | (1 << 4) | (1 << 6)
    assert all(f in dset for f in (f_456, f_467, f_0246, f_146, f_346))
    assert sup_facets(f_456) == [b_big]
    assert sup_facets(f_467) == [b_big]
    assert sup_facets(f_0246) == [g1]
    assert sup_facets(f_146) == sorted([g0, g2])
    assert sup_facets(f_346) == sorted([g0, g1, g2])
    assert all(b.bit_count() == 5 for b in (b_big, g0, g1, g2))
    f_4567 = f_456 | f_467
    f_46 = f_456 & f_467
    f_246 = (1 << 2) | f_46
    f_1346 = (1 << 1) | (1 << 3) | f_46
    assert (f_4567 & b_big) == f_4567 and (f_46 & b_big) == f_46 and (f_246 & b_big) == f_246
    assert (f_1346 & g0) == f_1346 and (f_1346 & g2) == f_1346
    assert (f_1346 & g1) != f_1346
    assert ((1 << 1) & b_big) == 0 and ((1 << 0) & b_big) == 0 and ((1 << 3) & b_big) == 0
    assert ((1 << 3) & f_146) == 0 and ((1 << 3) & f_0246) == 0
    return len(facets)


def verify_la_base_obstruction(delta):
    dset = set(delta)
    facets = [f for f in delta if not any(f != g and (f & g) == f for g in dset)]

    def sup_facets(face):
        return sorted(b for b in facets if (face & b) == face and b.bit_count() >= 3)

    f0 = (1 << 0) | (1 << 1) | (1 << 4)
    f1 = (1 << 0) | (1 << 2) | (1 << 4)
    f2 = (1 << 1) | (1 << 2) | (1 << 4)
    f3 = (1 << 2) | (1 << 3) | (1 << 5)
    assert sorted(facets) == sorted([f0, f1, f2, f3])
    assert sup_facets(1 << 3) == [f3]
    assert sup_facets(1 << 5) == [f3]
    assert sup_facets(1 << 4) == sorted([f0, f1, f2])
    assert sup_facets((1 << 0) | (1 << 1)) == [f0]
    assert sup_facets((1 << 0) | (1 << 2)) == [f1]
    assert sup_facets((1 << 1) | (1 << 2)) == [f2]
    assert ((1 << 3) & (1 << 5)) == 0
    assert ((1 << 4) & f3) == 0
    return len(facets)


def betti_over_Z(L):
    Llist = sorted(L)
    bot = min(Llist)
    betti = {}
    torsion = []
    for x in Llist:
        if x == bot:
            continue
        P = [y for y in Llist if y != bot and y != x and (y & x) == y]
        if not P:
            betti[1] = betti.get(1, 0) + 1
            continue
        chains = {}

        def dfs(c):
            k = len(c) - 1
            chains.setdefault(k, []).append(tuple(c))
            last = c[-1]
            for y in P:
                if y != last and (last & y) == last:
                    dfs(c + [y])

        for y in P:
            dfs([y])
        maxk = max(chains.keys())
        ranks = {0: 1}
        for k in range(1, maxk + 1):
            src, dst = chains[k], chains[k - 1]
            didx = {t: i for i, t in enumerate(dst)}
            M = sp.zeros(len(dst), len(src))
            for j, ch in enumerate(src):
                for pos in range(len(ch)):
                    sub = ch[:pos] + ch[pos + 1:]
                    M[didx[sub], j] += (-1) ** pos
            invs = [v for v in invariant_factors(M) if v != 0]
            ranks[k] = len(invs)
            for v in invs:
                if abs(v) != 1:
                    torsion.append((x, k, int(v)))
        ranks[maxk + 1] = 0
        for k in range(0, maxk + 1):
            h = len(chains[k]) - ranks[k] - ranks[k + 1]
            if h > 0:
                betti[k + 2] = betti.get(k + 2, 0) + h
    assert torsion == [], f"Unexpected torsion: {torsion}"
    return dict(sorted(betti.items()))


def verify_b1_product_shift():
    for m in range(1, 7):
        full = (1 << m) - 1
        target = set(range(full))
        covered = set()
        for i in range(m):
            a = (1 << i) - 1
            b = full ^ (1 << i)
            assert (a & b) == a and b.bit_count() == m - 1
            diff = b ^ a
            t = diff
            while True:
                face = a | t
                assert face not in covered
                covered.add(face)
                if t == 0:
                    break
                t = (t - 1) & diff
        assert covered == target
    L1_b = lcm_lattice_from_gens([3, 5, 9, 18, 20, 24])
    L2_b = frozenset({0, 13, 15, 28, 29, 30, 31})
    for d in (0, 1, 2):
        def prod_Bd(L):
            out = set()
            for x in L:
                for mask in range(1 << d):
                    out.add(x | (mask << 5))
            return frozenset(out)
        P1 = prod_Bd(L1_b)
        P2 = prod_Bd(L2_b)
        PA = frozenset(P1 | {x | (1 << (5 + d)) for x in P2})
        LA_b = frozenset(L1_b | {x | 32 for x in L2_b})
        assert len(P1) == len(L1_b) * (1 << d)
        assert len(P2) == len(L2_b) * (1 << d)
        assert len(PA) == len(LA_b) * (1 << d)
        assert_bounded_sublattice(P1, P2, f"P_base_d{d}")



def verify_smaller_pair(L1_ab, L2_ab):
    # Strictly smaller cardinality bounded atomistic counterexample (|Y|=9, |X|=23, |X#Y|=32)
    X = frozenset(L1_ab - {32})
    Y = frozenset((L2_ab - {32}) | {3})
    XY = frozenset(X | {x | 128 for x in Y})
    assert_lattice(X, 'X')
    assert_lattice(Y, 'Y')
    assert_lattice(XY, 'XY')
    assert_atomistic(X, 'X')
    assert_atomistic(Y, 'Y')
    assert_atomistic(XY, 'XY')
    assert_bounded_sublattice(X, Y, 'Y <= X')
    assert_amalgamation(X, Y, XY, 128, 'XY')
    assert len(Y) == 9 and len(X) == 23 and len(XY) == 32
    # Exact isomorphism Y ~= L2_ab via 32 -> 3
    phi_y = {x: (3 if x == 32 else x) for x in L2_ab}
    assert set(phi_y.values()) == Y
    for a in L2_ab:
        for b in L2_ab:
            assert ((a & b) == a) == ((phi_y[a] & phi_y[b]) == phi_y[a])
    # Exact link isomorphism link_{Delta(LA_ab)}({4,6}) ~= Delta(LA_base)
    return X, Y, XY


def verify_link_reduction(gens_ab, gens_base):
    H = (1 << 4) | (1 << 6)
    link_raw = [g & ~H for g in gens_ab]
    link_min = sorted({g for g in link_raw if not any(h != g and (h & g) == h for h in link_raw)})
    rmap = {0: 0, 1: 1, 2: 2, 3: 4, 5: 3, 7: 5}
    relab = sorted(sum((1 << rmap[i]) for i in range(8) if (g >> i) & 1) for g in link_min)
    assert relab == sorted(gens_base)
    return link_min


def main():
    data = json.loads(Path('data/witnesses.json').read_text(encoding='utf-8'))
    L1_ab = frozenset(data['L1_ab']['L'])
    L2_ab = frozenset(data['L2_ab']['L'])
    LA_ab = frozenset(data['LA_ab']['L'])
    L1_base = frozenset(data['L1_base']['L'])
    L2_base = frozenset(data['L2_base']['L'])
    LA_base = frozenset(data['LA_base']['L'])

    for L, nm in [(L1_ab, 'L1_ab'), (L2_ab, 'L2_ab'), (LA_ab, 'LA_ab'),
                  (L1_base, 'L1_base'), (L2_base, 'L2_base'), (LA_base, 'LA_base')]:
        assert_lattice(L, nm)
    assert_atomistic(L1_ab, 'L1_ab')
    assert_atomistic(L2_ab, 'L2_ab')
    assert_atomistic(LA_ab, 'LA_ab')
    assert_atomistic(L1_base, 'L1_base')
    assert not is_atomistic_bool(L2_base)
    assert_atomistic(LA_base, 'LA_base')

    assert_bounded_sublattice(L1_ab, L2_ab, 'L2_ab <= L1_ab')
    assert_bounded_sublattice(L1_base, L2_base, 'L2_base <= L1_base')
    assert_amalgamation(L1_ab, L2_ab, LA_ab, 128, 'LA_ab')
    assert_amalgamation(L1_base, L2_base, LA_base, 32, 'LA_base')

    summary = {}
    for nm in ['L1_ab', 'L2_ab', 'LA_ab', 'L1_base', 'L2_base', 'LA_base']:
        L = frozenset(data[nm]['L'])
        fvec = assert_canonical_realization(L, data[nm], nm)
        betti = betti_over_Z(L)
        summary[nm] = {
            'card_L': len(L),
            'card_A': len(data[nm]['A']),
            'n': data[nm]['n'],
            's': data[nm]['s'],
            'spdim': data[nm]['n'] - data[nm]['s'],
            'card_delta': len(data[nm]['delta']),
            'card_part': len(data[nm]['partition']),
            'fvec': fvec,
            'betti': betti,
            'pdim': max(betti.keys()),
        }
        print(f"OK {nm}: |L|={len(L)} |A|={len(data[nm]['A'])} n={data[nm]['n']} s={data[nm]['s']} spdim={data[nm]['n']-data[nm]['s']} |Delta|={len(data[nm]['delta'])} |P|={len(data[nm]['partition'])} Betti={betti} pdim={max(betti.keys())}")

    for b1, b2, ba, lbl in [
        (summary['L1_ab']['betti'], summary['L2_ab']['betti'], summary['LA_ab']['betti'], 'ab'),
        (summary['L1_base']['betti'], summary['L2_base']['betti'], summary['LA_base']['betti'], 'base'),
    ]:
        all_i = sorted(set(b1) | {k + 1 for k in b2} | set(ba))
        for i in all_i:
            lhs = ba.get(i, 0)
            rhs = b1.get(1, 0) + 1 if i == 1 else b1.get(i, 0) + b2.get(i - 1, 0)
            assert lhs == rhs, f"{lbl} Betti mismatch at i={i}: {lhs} != {rhs}"

    assert max(f.bit_count() for f in data['L2_ab']['delta']) == 3
    f_345 = (1 << 3) | (1 << 4) | (1 << 5)
    assert f_345 in set(data['L1_ab']['delta'])
    assert max(f.bit_count() for f in data['L1_ab']['delta'] if (f_345 & f) == f_345) == 4
    assert max(f.bit_count() for f in data['L2_base']['delta']) == 1
    assert max(f.bit_count() for f in data['L1_base']['delta'] if ((1 << 0) & f) == (1 << 0)) == 2

    nfac_ab = verify_la_ab_obstruction(data['LA_ab']['delta'])
    nfac_base = verify_la_base_obstruction(data['LA_base']['delta'])
    print(f"OK OBSTRUCTIONS: LA_ab (facets={nfac_ab}, 5-face MUS verified); LA_base (facets={nfac_base}, 3-line proof verified)")

    verify_b1_product_shift()
    verify_smaller_pair(L1_ab, L2_ab)
    verify_link_reduction(data["LA_ab"]["gens"], data["LA_base"]["gens"])
    print("OK B_1_PARTITION (m=1..6), B_d_SHIFT (d=0,1,2), SMALLER_PAIR (9,23,32), LINK_REDUCTION")

    Path('data/summary.json').write_text(json.dumps(summary, indent=2) + '\n', encoding='utf-8')
    print("VERIFY_ZERO_FLOAT_ALL_PASS")


if __name__ == '__main__':
    main()
