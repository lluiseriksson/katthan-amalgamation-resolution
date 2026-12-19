import json
import re
from pathlib import Path


def main():
    repo = Path('.')
    tex = (repo / 'paper' / 'main.tex').read_text(encoding='utf-8')
    summary = json.loads((repo / 'data' / 'summary.json').read_text(encoding='utf-8'))

    # 1. Single documentclass and zero forbidden dashes
    assert tex.count(r'\documentclass') == 1, 'Expected exactly one \\documentclass'
    assert '\u2013' not in tex and '\u2014' not in tex, 'Found en/em-dash'
    bad_dd = [ln for ln in tex.splitlines() if '--' in ln and '--fresh' not in ln]
    assert not bad_dd, f'Unexpected double hyphen: {bad_dd}'
    assert 'Lluis Eriksson' in tex and 'Lluís' not in tex, 'Author spelling check failed'
    assert 'axiom-free' not in tex.lower(), 'Must not claim axiom-free'
    assert 'proves exactness' not in tex.lower(), 'Must not claim mpmath proves exactness'

    # 2. Parse Table 1 (tab:summary) rows verbatim and verify every cell against summary.json
    label_map = {
        r'$L_2^{\mathrm{ab}}$': ('L2_ab', 'Yes'),
        r'$L_1^{\mathrm{ab}}$': ('L1_ab', 'Yes'),
        r'$L_1^{\mathrm{ab}} \# L_2^{\mathrm{ab}}$': ('LA_ab', 'Yes'),
        r'$L_2^{\mathrm{base}}$': ('L2_base', 'No'),
        r'$L_1^{\mathrm{base}}$': ('L1_base', 'Yes'),
        r'$L_1^{\mathrm{base}} \# L_2^{\mathrm{base}}$': ('LA_base', 'Yes'),
    }
    t1_match = re.search(r'\\label\{tab:summary\}.*?\\midrule(.*?)\\bottomrule', tex, re.S)
    assert t1_match, 'tab:summary not found'
    parsed = 0
    for raw_line in t1_match.group(1).splitlines():
        line = raw_line.strip()
        if not line or line == r'\midrule':
            continue
        assert line.endswith(r'\\'), f'Bad row ending: {line}'
        cells = [c.strip() for c in line[:-2].split('&')]
        assert len(cells) == 11, f'Expected 11 cells, got {len(cells)}: {cells}'
        key, exp_atom = label_map[cells[0]]
        s = summary[key]
        exp_betti = '$(' + ', '.join(str(s['betti'][str(i)]) for i in sorted(int(k) for k in s['betti'])) + ')$'
        assert cells[1] == exp_atom, f'{key} atom mismatch'
        assert int(cells[2]) == s['card_L'], f'{key} |L| mismatch'
        assert int(cells[3]) == s['card_A'], f'{key} |A| mismatch'
        assert int(cells[4]) == s['n'], f'{key} n mismatch'
        assert int(cells[5]) == s['card_delta'], f'{key} |Delta| mismatch'
        assert int(cells[6]) == s['s'], f'{key} s mismatch'
        assert int(cells[7]) == s['card_part'], f'{key} |P| mismatch'
        assert int(cells[8]) == s['spdim'], f'{key} spdim mismatch'
        assert cells[9] == exp_betti, f'{key} Betti mismatch: {cells[9]} vs {exp_betti}'
        assert int(cells[10]) == s['pdim'], f'{key} pdim mismatch'
        parsed += 1
    assert parsed == 6, f'Expected 6 rows in tab:summary, got {parsed}'

    # 3. Parse Table 2 (tab:fvec) rows verbatim and verify against summary.json
    t2_match = re.search(r'\\label\{tab:fvec\}.*?\\midrule(.*?)\\bottomrule', tex, re.S)
    assert t2_match, 'tab:fvec not found'
    parsed2 = 0
    for raw_line in t2_match.group(1).splitlines():
        line = raw_line.strip()
        if not line:
            continue
        cells = [c.strip() for c in line[:-2].split('&')]
        key, _ = label_map[cells[0]]
        exp_fv = '$(' + ', '.join(str(x) for x in summary[key]['fvec']) + ')$'
        assert cells[1] == exp_fv, f'{key} fvec mismatch: {cells[1]} vs {exp_fv}'
        parsed2 += 1
    assert parsed2 == 6, f'Expected 6 rows in tab:fvec, got {parsed2}'

    # 4. Parse Table 3 (tab:axioms) counts and declaration names against lean/AuditAxioms.lean
    audit_src = (repo / 'lean' / 'AuditAxioms.lean').read_text(encoding='utf-8')
    audited_names = set(re.findall(r'^#print axioms (\S+)', audit_src, re.M))
    t3_match = re.search(r'\\label\{tab:axioms\}.*?\\midrule(.*?)\\bottomrule', tex, re.S)
    assert t3_match, 'tab:axioms not found'
    tex_names = set()
    tex_total = 0
    for raw_line in t3_match.group(1).splitlines():
        line = raw_line.strip()
        if not line or line == r'\midrule':
            continue
        cells = [c.strip() for c in line[:-2].split('&')]
        cnt = int(cells[1])
        names = [n.replace(r'\_', '_') for n in re.findall(r'\\texttt\{([^}]+)\}', cells[2])]
        assert len(names) == cnt, f'Count mismatch in tab:axioms row: {cnt} vs {len(names)}'
        tex_names.update(names)
        tex_total += cnt
    assert tex_total == len(audited_names) == 57, f'Total audited mismatch: {tex_total} vs {len(audited_names)}'
    assert tex_names == audited_names, f'Name diff: {tex_names ^ audited_names}'

    print(f'TEX_PARITY_OK: tab:summary={parsed}/6, tab:fvec={parsed2}/6, tab:axioms={tex_total}/57')


if __name__ == '__main__':
    main()
