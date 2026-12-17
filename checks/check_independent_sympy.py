#!/usr/bin/env python3
"""Independent SymPy/mpmath cross-check of the constants of the monograph.

This script is deliberately independent of verify/*.py and of the Lean
files.  It recomputes from the formulas printed in paper/main.tex, at
50-digit precision (mpmath) or exactly (SymPy rationals and symbolic
integration):

  1. the spectral fee Phi of Proposition 4.1, from the definitions
     (C_P via the function H(T) of [E], D_+ and C^0 by symbolic
     integration), and its closed form;
  2. the eighteen calibration rows of Section 6 by adaptive quadrature
     with all kinks as breakpoints, printing the exact margins;
  3. the calibration consequences used in Lemma 6.1;
  4. every lambda budget of Propositions 5.3 and 7.1-7.3;
  5. the 24 cap cells of Theorem 1.2 (h, b), the reciprocal
     constants N, C, and the first covered order k_0 = 6;
  6. the unit sieve cutoffs j_* and the norm-test survivors of Section 9;
  7. the catalog of Theorem 1.1 (sum zero, norms, M^2 column).

Run:  python checks/check_independent_sympy.py
Exit status 0 and the final line ALL INDEPENDENT CHECKS PASSED mean success.
"""
import json
from pathlib import Path
import re
import sys

import mpmath as mp
import sympy as sp
from sympy import Rational as Q

mp.mp.dps = 80
FAILURES = []


def ok(cond, label):
    status = "OK" if cond else "FAIL"
    if not cond:
        FAILURES.append(label)
    return status


def mpf(x):
    """Convert a SymPy number to an mpmath number at full precision."""
    return mp.mpf(sp.N(x, 80).__str__()) if not isinstance(x, mp.mpf) else x


# ---------------------------------------------------------------- profile
# a(z) = 1_[1,9/2)(z) + 1_[4/3,4)(z)
CUTS = [Q(1), Q(4, 3), Q(4), Q(9, 2)]


def order(z):
    return int(bool(1 <= z) and bool(z < Q(9, 2))) + int(bool(Q(4, 3) <= z) and bool(z < 4))


z = sp.symbols("z", positive=True)
R = sp.integrate(1 / z**2, (z, 1, Q(9, 2))) + sp.integrate(1 / z**2, (z, Q(4, 3), 4))
BSTAR = sp.simplify(sp.integrate(1 / z, (z, 1, Q(9, 2))) + sp.integrate(1 / z, (z, Q(4, 3), 4)))
print("== Profile")
print(f"  R = {R}  [{ok(R == Q(23, 18), 'R')}],  B_* = {sp.nsimplify(sp.expand_log(BSTAR))}"
      f"  [{ok(sp.simplify(BSTAR - sp.log(Q(27, 2))) == 0, 'B*')}]")

# ---------------------------------------------------------------- 1. fee Phi
print("\n== 1. Spectral fee Phi (Proposition 4.1)")
s, t = sp.symbols("s t", positive=True)
# reciprocal frequency s = 1/z: intervals [l,h] with order w
IV = [(Q(2, 9), Q(1, 4), 1), (Q(1, 4), Q(3, 4), 2), (Q(3, 4), Q(1), 1)]
gamma = mp.euler
GAM = gamma + mp.log(2 * mp.pi)


def Hfun(T):
    T = mp.mpf(T)
    return (T * mp.log(T) - (T - 1) * mp.log(T - 1)) / (T - 1)


# C_P = 1/2 sum a_I^2 R(I)(H(T_I) - Gamma_0) - 1/2 sum_{I<J} a_I a_J int int 1/|s-s'|
CP = mp.mpf(0)
for (l, h, w) in IV:
    CP += mp.mpf(w * w) / 2 * mpf(h - l) * (Hfun(mpf(h) / mpf(l)) - GAM)
for i, (l, h, w) in enumerate(IV):
    for (u, v, j) in IV[i + 1:]:
        cross = sp.integrate(sp.integrate(1 / (t - s), (t, u, v)), (s, l, h))
        CP -= mp.mpf(w * j) / 2 * mpf(cross)
# D_+ = 1/4 int int a(1/s)a(1/s')/(s+s') ds ds'  (reflection sign +1)
DP = mp.mpf(0)
for (l, h, w) in IV:
    for (u, v, j) in IV:
        DP += mp.mpf(w * j) / 4 * mpf(sp.integrate(sp.integrate(1 / (s + t), (t, u, v)), (s, l, h)))
# C^0 = sum_p log p sum_{i>=1} int a(z) a(z/p^i) dz/z^2, computed in z-frequency
C0 = mp.mpf(0)
coef = {}
for p in sp.primerange(2, 50):
    for i in range(1, 8):
        q = p**i
        pts = sorted(set(CUTS + [c * q for c in CUTS]))
        tot = Q(0)
        for a_, b_ in zip(pts, pts[1:]):
            mid = (a_ + b_) / 2
            tot += order(mid) * order(mid / q) * (1 / a_ - 1 / b_)
        if tot:
            coef[q] = tot
            C0 += mpf(tot) * mp.log(p)
print(f"  overlap coefficients by prime power: {coef}  "
      f"[{ok(coef == {2: Q(29, 36), 3: Q(2, 9), 4: Q(1, 36)}, 'overlaps')}]")
PHI = (CP + DP + C0) / (2 * mpf(R))
L = mp.log
PHI_CLOSED = (100 * L(2) + 626 * L(3) - 160 * L(5) - 88 * L(11) + 34 * L(17)
              - 38 * L(19) - 164 * GAM) / 368
print(f"  C_P = {mp.nstr(CP, 30)}")
print(f"  D_+ = {mp.nstr(DP, 30)}")
print(f"  C^0 = {mp.nstr(C0, 30)}")
print(f"  Phi (definitions)  = {mp.nstr(PHI, 50)}")
print(f"  Phi (closed form)  = {mp.nstr(PHI_CLOSED, 50)}  "
      f"[{ok(abs(PHI - PHI_CLOSED) < mp.mpf(10)**-50, 'Phi closed form')}]")
print(f"  Phi < -.33454 with margin {mp.nstr(mp.mpf('-0.33454') - PHI, 12)}  "
      f"[{ok(PHI < mp.mpf('-0.33454'), 'fee')}]")
print(f"  Gamma = {mp.nstr(GAM, 20)} > 2.41508  [{ok(GAM > mp.mpf('2.41508'), 'Gamma')}]")
print(f"  B_*/2 = {mp.nstr(mpf(BSTAR) / 2, 15)} < 1.302  [{ok(mpf(BSTAR) / 2 < mp.mpf('1.302'), 'B*/2')}]")
print(f"  r_* = (3-sqrt5)/2 = {mp.nstr((3 - mp.sqrt(5)) / 2, 15)};  log(1/.381966)/2 = "
      f"{mp.nstr(L(1 / mp.mpf('.381966')) / 2, 15)} < s = .48122  "
      f"[{ok((3 - mp.sqrt(5)) / 2 > mp.mpf('.381966') and L(1 / mp.mpf('.381966')) / 2 < mp.mpf('.48122'), 's')}]")

# ---------------------------------------------------------------- 2. calibration
print("\n== 2. Calibration rows of Section 6 (I_j = RI_j / R; margins in units of 1e-8)")
S = [L(2) / 2 - L(3) / 4, L(2) / 2 + L(3) / 4]
PSCALE = mp.mpf(10)**8
ROWS = [(1, 1, 0, 436, 31262342), (1, 1, 1, 331, 14878602), (3, 2, 0, 1233, 82082528),
        (3, 2, 1, 1000, 35414709), (5, 4, 0, 2135, 149420226), (5, 4, 1, 1622, 69156625),
        (6, 5, 0, 2578, 181849129), (6, 5, 1, 1959, 84921635), (7, 6, 0, 3020, 213938527),
        (7, 6, 1, 2294, 100428661), (8, 7, 0, 3460, 245818291), (8, 7, 1, 2628, 115776409),
        (Q(7, 2), Q(5, 2), 0, 1462, 99465213), (Q(9, 2), Q(7, 2), 1, 1453, 61121364),
        (2, 1, 0, 750, 44200000), (2, 1, 1, 750, 12001123),
        (Q(5, 2), 1, 0, 1000, 45500000), (Q(5, 2), 1, 1, 500, 19000000)]


def gainI(c0, d0, j, w):
    """I_j(c0,d0,w) of Lemma 5.1, by quadrature with every kink as a breakpoint."""
    c0, d0, w = mpf(c0), mpf(d0), mpf(w)

    def integrand(zz):
        x = w * zz
        o = (1 if 1 <= zz < 4.5 else 0) + (1 if mp.mpf(4) / 3 <= zz < 4 else 0)
        if o == 1:
            return min(x / 2, c0 - x / 2) / zz**2
        if o == 2:
            return min(x, d0, 2 * c0 - x) / zz**2
        return mp.mpf(0)

    pts = {mp.mpf(1), mp.mpf(4) / 3, mp.mpf(4), mp.mpf(9) / 2}
    for k in (c0 / w, 2 * c0 / w, d0 / w, (2 * c0 - d0) / w):
        if 1 < k < 4.5:
            pts.add(k)
    pts = sorted(pts)
    total = mp.mpf(0)
    for a_, b_ in zip(pts, pts[1:]):
        total += mp.quad(integrand, [a_, b_])
    return (total - w * S[j]) / mpf(R)


VAL = {}
tuned, extra = [], []
print(f"  {'c0':>4} {'d0':>4} {'j':>2} {'1000w':>6} {'P*I_j':>22} {'listed':>10} {'margin/1e-8':>16}")
for (c0, d0, j, wm, lb) in ROWS:
    v = gainI(c0, d0, j, Q(wm, 1000))
    VAL[(c0, d0, j)] = v
    marg = v * PSCALE - lb
    # Exact symbolic value, with no numerical quadrature input.
    wq = Q(wm,1000)
    sj = sp.log(2)/2 + (-1 if j == 0 else 1)*sp.log(3)/4
    if c0 == Q(5,2):
        exact = (sp.log(Q(4,3))/2+Q(1,2)+Q(5,72)-sp.log(Q(9,8))/2-sj if j == 0
                 else 3*sp.log(Q(3,2))/4+Q(1,4)-sj/2)
    else:
        xx = d0**2*(2*c0-d0)**2/(24*wq**4)
        exact = wq*(sp.log(xx)/2-sj)+2*wq-17*Q(c0)/36
    delta = exact/R-Q(lb,10**8)
    ok(abs(mpf(delta)-marg/PSCALE)<mp.mpf('1e-50'),f"symbolic margin {c0},{d0},{j}")
    (extra if (c0,d0,j) in [(2,1,0),(Q(5,2),1,0),(Q(5,2),1,1)]
     else tuned).append(((c0, d0, j), marg))
    # closed form (6.1) where its hypothesis holds
    w = mpf(Q(wm, 1000))
    cf = ""
    if mp.mpf(4) / 3 <= mpf(d0) / w <= (2 * mpf(c0) - mpf(d0)) / w <= 4:
        X0 = mpf(d0)**2 * (2 * mpf(c0) - mpf(d0))**2 / (24 * w**4)
        closed = (w * (L(X0) / 2 - S[j]) + 2 * w - 17 * mpf(c0) / 36) / mpf(R)
        cf = "closed form " + ok(abs(closed - v) < mp.mpf(10)**-40, f"closed {c0},{d0},{j}")
        flo = int(mp.floor(PSCALE * L(X0)))
    print(f"  {str(c0):>4} {str(d0):>4} {j:>2} {wm:>6} {mp.nstr(v * PSCALE, 18):>22} {lb:>10} "
          f"{mp.nstr(marg, 10):>16}  [{ok(marg > 0, f'row {c0},{d0},{j}')}] {cf}")
ok(len(tuned)==15 and len(extra)==3,"margin split")
mt = [m for _, m in tuned]
print(f"  15 tuned rows: margins from {mp.nstr(min(mt), 14)} to {mp.nstr(max(mt), 14)} units of 1e-8")
for key, m in extra:
    print(f"  coarse row {key}: margin {mp.nstr(m / PSCALE, 14)} (= {mp.nstr(m, 8)} units of 1e-8)")
print(f"  [{ok(mp.mpf('0.29') <= min(mt) and max(mt) <= mp.mpf('9.70'), 'tuned margin range 0.29-9.70')}]"
      " tuned margins lie in [0.29, 9.70] units of 1e-8")
print(f"  [{ok(all(mp.mpf('4.3e-4') <= m / PSCALE <= mp.mpf('8.5e-4') for _, m in extra), 'coarse margin range')}]"
      " coarse margins lie in [4.3e-4, 8.5e-4]")
# R I_j values of the last two rows, as printed after the table
v1 = (L(mp.mpf(4) / 3) / 2 + mp.mpf(1) / 2 + mp.mpf(5) / 72 - L(mp.mpf(9) / 8) / 2 - S[0])
v2 = (3 * L(mp.mpf(3) / 2) / 4 + mp.mpf(1) / 4 - S[1] / 2)
print(f"  printed R*I_j for (5/2,1,0),(5/2,1,1): "
      f"[{ok(abs(v1 / mpf(R) - VAL[(Q(5, 2), 1, 0)]) < 1e-40 and abs(v2 / mpf(R) - VAL[(Q(5, 2), 1, 1)]) < 1e-40, 'last two closed')}]")
# floors of P log X0 printed in the table
FLOORS = [14239831, 124449378, 14302835, 98082925, 14418724, 124341400, 14458667, 124290573,
          14332086, 124316011, 14314126, 124332321, 14346098, 124244675, 16989903, 16989903]
fl_ok = True
for (c0, d0, j, wm, lb), fl in zip(ROWS, FLOORS):
    w = mpf(Q(wm, 1000))
    X0 = mpf(d0)**2 * (2 * mpf(c0) - mpf(d0))**2 / (24 * w**4)
    fl_ok &= int(mp.floor(PSCALE * L(X0))) == fl
print(f"  column floor(P log X_0) for 16 rows  [{ok(fl_ok, 'floor column')}]")

# ---------------------------------------------------------------- 3. Lemma 6.1
print("\n== 3. Calibration consequences (Lemma 6.1)")
T = Q(11535, 100000)
DK = {5: Q(3030790, 10**8), 6: Q(2517312, 10**8), 7: Q(2153207, 10**8), 8: Q(1881325, 10**8)}
d = lambda k: DK[min(k, 8)]
G = lambda k: T - d(k) / k
LB = {(c0, d0, j): Q(lb, 10**8) for (c0, d0, j, wm, lb) in ROWS}
first = LB[(1, 1, 0)] + LB[(1, 1, 1)]
print(f"  first two lower bounds {float(first)} > 4T = {float(4 * T)}  [{ok(first > 4 * T, 'increment')}]")
for k in range(5, 9):
    pair = LB[(k, k - 1, 0)] + LB[(k, k - 1, 1)]
    print(f"  k={k}: {float(pair):.8f} >= 4(kT-d_k) = {float(4 * (k * T - d(k))):.8f}  "
          f"[{ok(pair >= 4 * (k * T - d(k)), f'pair {k}')}]")
print(f"  2(T+d_5-d_6) = {float(2 * (T + d(5) - d(6))):.8f} < .241  "
      f"[{ok(2 * (T + d(5) - d(6)) < Q(241, 1000), 'dyadic Y rate')}]")

# ---------------------------------------------------------------- 4. budgets
print("\n== 4. Local budgets (Propositions 5.3, 7.1-7.3), exact rationals")
RR = Q(23, 18)
D0 = lambda l: (Q(l) / 2 - Q(3, 8)) / RR
D1 = lambda l: (Q(l) / 2 - Q(29, 72)) / RR
# Proposition 5.3 word sums
for Lv in [Q(1), Q(3, 2), Q(2), Q(19, 8), Q(15, 8), Q(5, 2)]:
    close = Q(1, 9) * ((1 - Lv) / 2 + Q(1, 4)) + Q(5, 36) * (1 - Lv) / 2 + Q(1, 4) * (2 - 3 * Lv) / 2
    anyc = Q(1, 9) * (1 - Lv) / 2 + Q(5, 36) * (1 - Lv) / 2 + Q(1, 4) * (2 - 3 * Lv) / 2
    ok(close == -(Lv / 2 - Q(29, 72)) and anyc == -(Lv / 2 - Q(3, 8)), f"dyadic words {Lv}")
for Lv, c in [(Q(1), Q(7, 23)), (Q(1, 2), Q(5, 46))]:
    tot = Q(1, 12) * min(Q(1, 2), 1 - Lv) + Q(1, 36) * min(Q(0), 1 - 3 * Lv) - Lv / 3
    ok(-tot / RR == c, f"ternary words {Lv}")
ok(Q(1, 2) / (2 * RR) == Q(9, 46), "1/(4R)")
print(f"  Prop 5.3 cost table: D_1, D_0, 7/23, 5/46, 1/(4R)=9/46  "
      f"[{'FAIL' if any(f.startswith(('dyadic words', 'ternary words', '1/(4R)')) for f in FAILURES) else 'OK'}]")
a = lambda key: LB[key]
J = (a((Q(7, 2), Q(5, 2), 0)) + a((Q(9, 2), Q(7, 2), 1))) / 4
BUD = [
    ("7.1 X, e=2", 2 * T - (a((2, 1, 0)) + a((2, 1, 1))) / 4 + 1 / (24 * RR), Q(9, 46), "<"),
    ("7.1 Y, e=2", 6 * T - (a((3, 2, 0)) + a((3, 2, 1))) / 2, Q(9, 46), "<"),
    ("7.2 X, e=2", 5 * T / 2 + Q(7, 46) - Q(1, 8) - a((2, 1, 1)) / 4, Q(7, 23), "<"),
    ("7.2 Y, e=2", 5 * T - Q(1, 4) - a((2, 1, 1)) / 2, Q(7, 23), "<"),
    ("7.2 X, e=1", 5 * T + Q(5, 92) - Q(1, 8) - J, Q(5, 46), "<"),
    ("7.2 Y, e=1", 10 * T - Q(1, 4) - 2 * J, Q(5, 46), "<"),
    ("7.3 X unit, odd D: D_1(1)", D1(1), Q(7, 92), "<="),
    ("7.3 X unit, D=44,76: D_1(15/8)", D1(Q(15, 8)), Q(77, 184), "<="),
    ("7.3 X nu(A)=5/2, D=44,76", 5 * T / 2 + D0(Q(3, 2)) - Q(1, 6), Q(77, 184), "<"),
    ("7.3 X m>=3 unramified", 5 * T - Q(1, 4) - (a((3, 2, 0)) + a((3, 2, 1))) / 4, Q(7, 92), "<"),
    ("7.3 X m>=3, D=44,76", 3 * T - Q(1, 4) + D0(Q(3, 2)) / 2 + (Q(3, 2) - 1) / (4 * RR), Q(77, 184), "<"),
    ("7.3 Y unit, odd D: D_0(1)", D0(1), Q(241, 1000), "<="),
    ("7.3 Y unit, D=44,76: D_0(2)", D0(2), Q(45, 92), "<="),
    ("7.3 Y D=44,76, m=3", 6 * T - (a((2, 1, 0)) + a((2, 1, 1))) / 2, Q(45, 92), "<"),
    ("7.3 Y D=44,76, m>=7/2", 7 * T - (a((Q(5, 2), 1, 0)) + a((Q(5, 2), 1, 1))) / 2, Q(45, 92), "<"),
]
for k in range(6, 13):
    BUD.append((f"7.3 Y unramified k={k}", 2 * (T + d(k - 1) - d(k)), Q(241, 1000), "<"))
for name, lhs, rhs, rel in BUD:
    good = lhs < rhs if rel == "<" else lhs <= rhs
    print(f"  {name:<30} {float(lhs):.10f} {rel} {float(rhs):.10f}  margin {float(rhs - lhs):.3e}  "
          f"[{ok(good, name)}]")

# ---------------------------------------------------------------- 5. caps
print("\n== 5. Cap cells of Theorem 1.2 and reciprocal constants")
P = 10**8
U = lambda p: Q(1 + int(mp.floor(P * L(p))), P)
ROOT = Path(__file__).resolve().parents[1]
src = (ROOT / 'paper' / 'main.tex').read_text()
logs = (ROOT / 'verify' / 'endpoints.txt').read_text().splitlines()
constants, logs, cubics, leanrows, unitlogs = json.loads('['+re.sub(r'\]\n\[', '],[', '\n'.join(logs))+']')
ok(constants == [41,48122,36800000,27280000,130200000,33454000,241], 'reported constants')
for i,(c0,d0,j,wm,lb) in enumerate(ROWS):
    tableline = '&'.join(map(str,[c0,d0,j,wm,FLOORS[i] if i<16 else '',lb]))
    margin = int(mp.floor((VAL[c0,d0,j]-mp.mpf(lb)/P)*10**16))
    tableline += '&'+str(margin)
    ok(tableline in src,f'printed calibration {i+1}')
args = [(2,1),(3,1),(5,1),(11,1),(17,1),(19,1),(37,1),(41,1),(73,1),(27,2),
        (4357,1000),(17256,10000),(1852,1000),(100,1),(62831852,10**7),
        (1000000,381966),(4,3),(9,8),(3,2)]
ok([(a,b) for a,b,_,_ in logs]==args,'log inputs')
for a,b,lo,hi in logs:
    val = P*L(mp.mpf(a)/b)
    ok(lo < val < hi == lo+1,f'log enclosure {a}/{b}')
ok(mp.floor(10**5*L(1/mp.mpf('.381966'))/2)+1 == constants[1], 'shift rounding')
ok((mp.floor(1000*L(mp.mpf('4.357'))/4)+1)*100000 == constants[2], 'X rounding')
ok((mp.floor(10000*L(mp.mpf('1.7256'))/2)+1)*10000 == constants[3], 'Y rounding')
ok((mp.floor(1000*mpf(BSTAR)/2)+1)*100000 == constants[4], 'mass rounding')
ok(mp.floor(-PHI*10**5)*1000 == constants[5], 'fee grid')
ok(sp.floor(2000*(T+d(5)-d(6)))+1 == constants[6], 'dyadic grid')
ok(len(cubics)==32,'number of cells')
for i,(xx,yy) in enumerate(cubics):
    for v,z_ in [(33+i,xx),(32-i,yy)]:
        pol = lambda w: w**3-3*mp.root((mp.mpf(v)/32)**2,3)*w-2*mp.mpf(33+i)/32
        zr = mp.findroot(pol,(mp.mpf('1.5'),mp.mpf('3')))
        ok(z_-1 <= 10000*zr < z_ and xx*yy < 435700000, f'cubic {i},{v}')
ok(mp.mpf('2.087')**3-3*mp.mpf('2.087') > 2*mp.sqrt(2) and
   mp.mpf('2.087')**2<mp.mpf('4.357'), 'common leader')
ok(L(2)/6+L(mp.mpf('1.852'))/4 < mp.mpf('.2728') and
   mp.mpf('.852')**3 > mp.mpf('.618034') and
   mp.mpf('.7256')**3 > 1-mp.sqrt((3-mp.sqrt(5))/2), 'sixth roots')
print("  Cross-checked the 19 log intervals, 64 cubic bounds and all global rounding grids.")
SH = Q(48122, 100000)


def L2(D, k):
    if k == 5:
        return Q(77,184) if D%2==0 else Q(7,92)
    return Q(45,92) if D%2==0 else Q(241,1000)


def cap(D, k):
    r = 1 if k == 5 else 2
    Fn = Q(368, 1000) if k == 5 else Q(2728, 10000)
    L3 = Q(7, 23) if 3 in sp.factorint(D) else Q(5, 46)
    B = Fn - Q(33454, 100000) + L2(D, k) * U(2) + (Q(1, 4) + L3) * U(3)
    for p in sp.factorint(D):
        if p > 3:
            B += Q(9,46)*U(p)
    return (B + r * G(k) * SH) / (r * (G(k) - Q(1, 12)))


FIELDS = (37,41,44,57,73,76)
rtext = (ROOT / 'verify' / 'results.txt').read_text()
TABLE, RESULTS, JSTAR = {}, {}, {}
for row in leanrows:
    D,js,N,C,*cells = row
    JSTAR[D] = js
    TABLE[D] = [(Q(cells[i],100000),cells[i+1]) for i in range(0,16,4)]+[N,C]
    ok(f'D={D} N={N} C={C}' in rtext, f'transcript N,C {D}')
    textrow = [str(D),*[txt for h,b in TABLE[D][:4] for txt in
             [f'{int(h)}.{int(h*100000)%100000:05d}',str(b)]],str(N),str(C)]
    ok('&'.join(textrow) in re.sub(r'\s+', '', src),f'printed caps {D}')
    ok(f'{D}&6&5&(2^{{41}},\\exp\\Cal_{{{D}}}(5))&2^{{{cells[1]}}}' in src,f'open interval {D}')
    for k in range(5,9):
        off = (k-5)*4
        RESULTS[D,k] = Q(cells[off+2],100000*cells[off+3])
        ok(RESULTS[D,k]==cap(D,k),f'kernel ratio {D},{k}')
ok(tuple(TABLE)==FIELDS,'fields in report')
for D in FIELDS:
    line, = [l for l in rtext.splitlines() if l.startswith(f'join {D} 5 41 ')]
    info = line.split()
    counts = [info[i] for i in [1,4,5,7,8,9]]+[str({41:2,57:2,76:1}.get(D,0))]
    ok('&'.join(counts) in src,f'printed join {D}')
checked = set()
for line in rtext.splitlines():
    if line.startswith("D="):
        cur = int(line.split()[0][2:])
    elif "comparison=" in line:
        _,comp,hw,bw = line.split()
        kk = int(line.split()[0][2:])
        h,b = TABLE[cur][kk-5]
        ok(Q(comp.split('=')[1])==RESULTS[cur,kk] and Q(hw[2:])==h and int(bw[4:])==b,
           f'transcript cap {cur},{kk}')
        checked.add((cur,kk))
ok(len(checked)==24,'transcript coverage')
l2 = U(2)-Q(1,P)
lq = {37: U(3)-Q(1,P)}
for D in FIELDS:
    cells = []
    for k in range(5, 9):
        h, b = TABLE[D][k - 5]
        c = cap(D, k)
        good = (h - Q(1, 10**5) <= c < h < b * l2) and ((b - 1) * U(2) <= c)
        good &= RESULTS[D,k]==c and mp.floor(mpf(c)/L(2))+1==b
        cells.append(f"k={k}: {float(c):.7f} < {float(h)}, 2^{b} [{ok(good, f'cap {D},{k}')}]")
    print(f"  D={D:>2}  " + ";  ".join(cells))
    N, C = TABLE[D][4], TABLE[D][5]
    lqD = lq.get(D, l2)
    lastN = 2 * cap(D, N + 1) < (N + 1) * lqD and 2 * cap(D, N) >= N * lqD
    goodC = all((j - 1) * cap(D, j) < C for j in range(5, N + 1)) and \
        max((j - 1) * cap(D, j) for j in range(5, N + 1)) > C - 1
    mono = all(cap(D, k) > cap(D, k + 1) for k in range(6, N + 2)) and cap(D, 5) > 30 and cap(D, 5) > cap(D, 6)
    k0 = cap(D, 6) <= 41 * mpf(L(2)) and cap(D, 5) > 41 * mpf(L(2))
    print(f"        N={N} (2Cal(N+1)<(N+1)l_q, sharp) [{ok(lastN, f'N {D}')}],  C={C} [{ok(goodC, f'C {D}')}],"
          f"  strict decrease [{ok(mono, f'mono {D}')}],  k_0=6 [{ok(k0, f'k0 {D}')}]")
print(f"  {len(checked)} comparisons checked against the exact transcript and Lean report.")

# ---------------------------------------------------------------- 6. unit sieve
print("\n== 6. Unit sieve (Section 9)")
UNITS = {37:(5,2),41:(27,10),44:(10,3),57:(131,40),73:(943,250),76:(170,39)}
BEXP = {D: TABLE[D][0][1] for D in TABLE}
SURV = {D: ([(1,1,64),(1,-1,64),(2,-1,4096)] if D==41 else []) for D in FIELDS}


def five_full(n):
    if n == 1:
        return True
    f = sp.factorint(n, limit=10**5)
    rest = 1
    for p, e in f.items():
        if p < 10**5:
            if e < 5:
                return False
        else:
            rest *= p**e
    if rest == 1:
        return True
    # every prime factor of rest exceeds 1e5 and rest < 10^50 = (1e5)^10,
    assert rest < 10**50
    # so rest must be p^e with e >= 5 for a single prime p
    pp = sp.perfect_power(rest)
    return bool(pp) and all(ee * pp[1] >= 5 for ee in sp.factorint(pp[0]).values())


ok([x[0] for x in unitlogs]==list(UNITS),'regulator table')
for (D, root, lower, upper) in unitlogs:
    ea, eb = UNITS[D]
    th = (D % 2 + sp.sqrt(D)) / 2
    eps = ea + eb * th
    epsf = mpf(sp.N(eps, 80))
    ok(root < mp.sqrt(D)*10**12 < root+1 and lower < P*L(epsf) < upper == lower+1,
       f'regulator grid {D}')
    for sqbound in (root,root+1):
        ep = ea + eb*(D%2 + mp.mpf(sqbound)/10**12)/2
        ok(lower < P*L(ep) < upper, f'unit arguments {D}')
    js = 1+int(mp.floor(2 * BEXP[D] * L(2) / L(epsf)))
    jok = epsf**(js - 1) < mp.mpf(2)**(2 * BEXP[D]) <= epsf**js and js == JSTAR[D]
    ok(str(D)+'&'+str(js)+'&' in src and f'{D} {js} {SURV[D]}' in rtext,
       f'unit exponent in paper and transcript {D}')
    # Check all possible traces by the Pell equations in SymPy.
    Neps = sp.expand(eps * (ea + eb * ((D % 2 - sp.sqrt(D)) / 2)))
    t_, c_ = D % 2, D // 4
    smaller = []
    for y in range(1,1+int(sp.floor((eps+1)/sp.sqrt(D)))):
        for rhs in (4,-4):
            u,exact = sp.integer_nthroot(D*y*y+rhs,2)
            if exact and (u-y*t_)%2==0 and 1 < (u+y*sp.sqrt(D))/2 < eps:
                smaller.append((u,y))
    tr = int(sp.expand(2 * ea + eb * t_))
    u_ = int(Neps)
    Lseq = [2, tr]
    while len(Lseq) < js:
        Lseq.append(tr * Lseq[-1] - u_ * Lseq[-2])
    found = []
    for j in range(js):
        for eta in (1, -1):
            n = abs(1 + u_**j + eta * Lseq[j])
            if n == 0:
                continue
            if five_full(n):
                found.append((j, eta, n))
    # exact check of the Lucas formula at the survivors
    luc = all(abs(sp.expand((1 + eta * eps**j) * (1 + eta * (ea + eb * ((D % 2 - sp.sqrt(D)) / 2))**j))) == n
              for (j, eta, n) in found)
    print(f"  D={D:>2}  eps={eps}, N(eps)={Neps} [{ok(2 < epsf < 2137 and not smaller and Neps in (1, -1), f'unit {D}')}]  "
          f"j_*={js} [{ok(jok, f'jstar {D}')}]  survivors={found} [{ok(found == SURV[D] and luc, f'sieve {D}')}]")

# ---------------------------------------------------------------- 7. catalog
print("\n== 7. Catalog of Theorem 1.1")
# Independently recover the ideal orders. At a split prime p take the
# content exponent and subtract it from the exponent of the norm.
def orders_of(a,b,n,disc):
    ans = []
    for p,r in sp.factorint(abs(n)).items():
        chi = sp.kronecker_symbol(disc,p)
        if chi==1:
            lo = sp.factorint(sp.gcd(a,b)).get(p,0)
            ans += [int(u) for u in (lo,r-lo) if u]
        elif chi==0:
            ans.append(r)
        else:
            assert r%2==0
            ans.append(r//2)
    return sorted(ans)


ok(orders_of(28,10,64,41)==orders_of(-26,-10,-64,41)==[1,5], 'split exclusions')
ok(orders_of(64,0,4096,41)==[6,6], 'split survivor')
CAT = [(41,(-37,10),(-27,-10),(64,0),(1729,640),[6,6]),
       (41,(-2,5),(-1,0),(3,-5),(254,5),[8,8]),
       (57,(-459,108),(-50,11),(509,-119),(1174,351),[7,8,8]),
       (57,(-1,0),(-1,3),(2,-3),(127,3),[7,7]),
       (76,(-32,-13),(-32,13),(64,0),(4235,832),[7,7,12])]
ok(rtext.count(' M^2 ')==len(CAT),'catalog cardinality')
for (D, *X, M2, orders) in CAT:
    sq = sp.sqrt(D)
    th1, th2 = (D % 2 + sq) / 2, (D % 2 - sq) / 2
    s1 = [x[0] + x[1] * th1 for x in X]
    s2 = [x[0] + x[1] * th2 for x in X]
    zero = sp.expand(sum(s1))==0
    M1 = max(abs(v) for v in s1)
    M2r = max(abs(v) for v in s2)
    target = M2[0]+M2[1]*th1
    norms = [int(sp.expand(a_*b_)) for a_,b_ in zip(s1,s2)]
    good = zero and sp.expand(M1*M2r-target)==0
    actual = [e for (a0,b0),n in zip(X,norms) for e in orders_of(a0,b0,n,D)]
    good &= actual==orders
    for i in range(3):
        cols = []
        for x,y in (X[i], X[i-1]):
            cols.extend([(x,y),((D//4)*y,x+(D%2)*y)])
        mat = sp.Matrix(cols)
        minors = [mat[[j,k],:].det() for j in range(4) for k in range(j)]
        good &= sp.gcd_list(minors)==1
    entry = '&'.join(map(str,[D,*X,M2,min(orders)])).replace(' ','')
    good &= entry in src
    good &= f'{tuple(X)} norms {tuple(norms)} M^2 {M2} order {min(orders)}' in rtext
    eps_ = UNITS[D][0]+UNITS[D][1]*th1
    good &= bool(1/eps_ <= M1/M2r < eps_)
    good &= X == sorted(X) and X >= sorted([(-a,-b) for a,b in X])
    good &= any(sorted(sp.expand(sp.radsimp(f*y)) for y in s2)==sorted(s1)
                for f in (sp.Integer(1),-1/eps_))
    print(f"  D={D:>2} {X} norms={norms} orders={actual} M^2={mp.nstr(mpf(target), 50)}  [{ok(good, f'catalog {D} {X}')}]")

print()
if FAILURES:
    print("FAILURES:", FAILURES)
    sys.exit(1)
print("ALL INDEPENDENT CHECKS PASSED")
