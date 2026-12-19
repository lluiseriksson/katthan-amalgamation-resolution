import json
from pathlib import Path
from mpmath import mp, mpf, power

mp.dps = 50


def hilbert_eval_from_fvec(fvec, t):
    r = t / (mpf(1) - t)
    s = mpf(0)
    for k, fk in enumerate(fvec):
        s += mpf(fk) * power(r, k)
    return s


def hilbert_eval_from_part(partition, t):
    s = mpf(0)
    om = mpf(1) - t
    for a, b in partition:
        s += power(t, a.bit_count()) / power(om, b.bit_count())
    return s


def main():
    data = json.loads(Path('data/witnesses.json').read_text(encoding='utf-8'))
    max_err = mpf(0)
    test_ts = [mpf(1) / mpf(3), mpf(1) / mpf(5), mpf(1) / mpf(7)]
    for name in ['L1_ab', 'L2_ab', 'LA_ab', 'L1_base', 'L2_base', 'LA_base']:
        entry = data[name]
        delta = entry['delta']
        n = entry['n']
        fvec = [sum(1 for f in delta if f.bit_count() == k) for k in range(n + 1)]
        for t in test_ts:
            h1 = hilbert_eval_from_fvec(fvec, t)
            h2 = hilbert_eval_from_part(entry['partition'], t)
            err = abs(h1 - h2)
            if err > max_err:
                max_err = err
            assert err < mpf('1e-45'), f"{name} Hilbert mismatch at t={t}: {err}"
    print(f"HP_CHECK_50DPS_OK max_err={mp.nstr(max_err, 6)} (18 numerical evaluations; cross-check only, not exact proof)")


if __name__ == '__main__':
    main()
