import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'scripts'))
import verify_zero_float as vzf
import check_ast

DATA = json.loads((Path(__file__).resolve().parent.parent / 'data' / 'witnesses.json').read_text(encoding='utf-8'))


def test_ast_zero_float():
    assert check_ast.audit_file(Path(__file__).resolve().parent.parent / 'scripts' / 'verify_zero_float.py') == (0, 0, 0)


def test_atomistic_and_sublattice():
    L1 = frozenset(DATA['L1_ab']['L'])
    L2 = frozenset(DATA['L2_ab']['L'])
    LA = frozenset(DATA['LA_ab']['L'])
    for L, nm in [(L1, 'L1_ab'), (L2, 'L2_ab'), (LA, 'LA_ab')]:
        vzf.assert_lattice(L, nm)
        vzf.assert_atomistic(L, nm)
    vzf.assert_bounded_sublattice(L1, L2, 'L2_ab <= L1_ab')
    vzf.assert_amalgamation(L1, L2, LA, 128, 'LA_ab')


def test_canonical_realizations_and_partitions():
    for nm in ['L1_ab', 'L2_ab', 'LA_ab', 'L1_base', 'L2_base', 'LA_base']:
        vzf.assert_canonical_realization(frozenset(DATA[nm]['L']), DATA[nm], nm)


def test_obstruction_proofs():
    assert vzf.verify_la_ab_obstruction(DATA['LA_ab']['delta']) == 13
    assert vzf.verify_la_base_obstruction(DATA['LA_base']['delta']) == 4


def test_exact_spdim_values():
    assert DATA['L2_ab']['n'] - DATA['L2_ab']['s'] == 2
    assert DATA['L1_ab']['n'] - DATA['L1_ab']['s'] == 3
    assert DATA['LA_ab']['n'] - DATA['LA_ab']['s'] == 4
    assert DATA['L2_base']['n'] - DATA['L2_base']['s'] == 2
    assert DATA['L1_base']['n'] - DATA['L1_base']['s'] == 3
    assert DATA['LA_base']['n'] - DATA['LA_base']['s'] == 4


def test_betti_and_product_shift():
    b1 = vzf.betti_over_Z(frozenset(DATA['L1_ab']['L']))
    b2 = vzf.betti_over_Z(frozenset(DATA['L2_ab']['L']))
    ba = vzf.betti_over_Z(frozenset(DATA['LA_ab']['L']))
    assert b1 == {1: 8, 2: 11, 3: 5, 4: 1}
    assert b2 == {1: 4, 2: 3}
    assert ba == {1: 9, 2: 15, 3: 8, 4: 1}
    vzf.verify_b1_product_shift()
