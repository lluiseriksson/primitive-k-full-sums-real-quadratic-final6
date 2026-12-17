"""Fast continuous-integration replay of verify/results.txt.

The full replay (verify/replay.sh) runs the C++20 join at the paper's
cutoff 2^41, which tests 61,685,074,940 pairs and needs several minutes on
many cores. This script reproduces, within a CI time budget:

1. every line of verify/results.txt except the three join counters
   (pairs, hits, primitive_hits) at 2^41: the zero-float AST audit, all
   comparison caps, the calibration margin floors, the unit sieve and the
   catalog lines, byte for byte;
2. the 2^41 Euler columns (prime ideals, ideals, norm digest) of every join
   line, recomputed from the splitting symbols;
3. the real C++20 join, compiled with -Wall -Wextra -Werror -ftrapv, for all
   six fields at the intermediate cutoff 2^CI_BITS, with every anchor
   validated (distinctness, embedding range, coordinate content, Euler
   multiplicities by norm) and every primitive hit checked against the
   catalog.

Run from the repository root:  python -W error checks/ci_fast_replay.py
"""
import io
import sys
from contextlib import redirect_stdout
from os import environ
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'verify'))

import bounds  # noqa: E402
import verify_zero_float as v  # noqa: E402
from arithmetic import euler, small_join, unit_sieve, norm, height2, depth, inside  # noqa: E402
from bounds import FIELDS, check  # noqa: E402

CI_BITS = int(environ.get('CI_BITS', '34'))


def expected_text():
    """Rebuild verify/results.txt with the 2^41 join counters left symbolic."""
    out = io.StringIO()
    with redirect_stdout(out):
        check(v.audit() == (0, 0, 0), 'AST')
        print('AST=(0,0,0)')
        bounds.verify()
        print('Calibration margin floors at scale 10^16', bounds.margin_indices())
        print('Unit sieve (exponent excluded, norm survivors, accepted orbits)')
        for d in FIELDS:
            n, candidates, e = unit_sieve(d)
            print(d, n, candidates, sorted(e))
            check(e == {t for t in v.EXPECTED[d]
                        if sum(abs(norm(d, x)) == 1 for x in t) >= 2}, 'units')
        print('join D k bits prime_ideals ideals norm_sum_mod_2^64 pairs hits primitive_hits')
        for d in FIELDS:
            classes = set(v.EXPECTED[d])
            check(small_join(d, 10) == classes, ('small join', d))
            p, n, digest = euler(d, v.BITS)
            print(f'join {d} 5 {v.BITS} {p} {n} {digest} <pairs> <hits> <primitive_hits>')
            for t in sorted(classes):
                print(' ', t, 'norms', tuple(norm(d, x) for x in t),
                      'M^2', height2(d, t), 'order', depth(d, t) or 'infinite')
            start = next(k for k in range(5, 9) if bounds.limits(d, k)[1] <= v.BITS)
            check(start == 6, 'first coverage')
            print(f'  classes={len(classes)} k0={start} open k=5 above 2^{v.BITS} below exp(comparison)')
        print('All checks passed.')
    return out.getvalue().splitlines()


def compare_results():
    saved = (ROOT / 'verify' / 'results.txt').read_text().splitlines()
    rebuilt = expected_text()
    check(len(saved) == len(rebuilt), 'results.txt line count')
    joins = 0
    for s, r in zip(saved, rebuilt):
        if r.startswith('join ') and '<pairs>' in r:
            sw, rw = s.split(), r.split()
            check(sw[:7] == rw[:7] and len(sw) == 10, ('join line', s))
            pairs, hits, prim = map(int, sw[7:10])
            check(len(v.EXPECTED[int(sw[1])]) <= prim <= hits <= pairs, ('join counters', s))
            joins += 1
        else:
            check(s == r, ('results.txt mismatch', s, r))
    check(joins == len(FIELDS), 'join lines')
    print(f'results.txt: {len(saved)} lines reproduced; Euler columns of {joins} joins at 2^{v.BITS} match')


def ci_join():
    with TemporaryDirectory() as tmp:
        binary = v.build(tmp)
        total = 0
        for d in FIELDS:
            last, classes = v.read(d, CI_BITS, v.execute(binary, d, CI_BITS))
            want = {t for t in v.EXPECTED[d] if inside(d, t, CI_BITS)}
            check(classes == want, ('CI join classes', d, classes))
            total += int(last.split()[7])
            print(last, f'classes={len(classes)}')
    print(f'C++ join at 2^{CI_BITS}: {total} pairs, all anchors validated, catalog reproduced')


if __name__ == '__main__':
    compare_results()
    ci_join()
    print('CI FAST REPLAY PASSED')
