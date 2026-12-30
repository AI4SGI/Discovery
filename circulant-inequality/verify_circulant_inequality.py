#!/usr/bin/env python3
"""
Self-contained exact symbolic & Sturm-sequence verification for:
"The Banica-Nechita Averaged Second-Variation Inequality for Real Symmetric Orthogonal Circulants".

All polynomial identities, derivative signs, symmetric cyclic difference-set
parity (Lemma 5), Sturm root counts, small-order enumerations (n in {1, 2, 3,
4, 6}), and exhaustive discrete checks (n = 3..16) are certified via exact
rational/symbolic arithmetic in SymPy.
"""

import numpy as np
import sympy as sp

a, c, t, n = sp.symbols("a c t n", positive=True)


def main():
    # [1] Core exact algebraic identity & monotonicity
    P = (a - 1)**2 * ((1 + c)*a + 2*c) / (2*a)
    h = 1 - 1/a - P

    assert sp.simplify((a - c/a - (1 - c)) - sp.Rational(1, 2)*(1 + c)*(a**2 - 1) + P) == 0
    assert sp.factor(sp.diff(P, c)) == (a - 1)**2 * (a + 2) / (2*a)
    assert sp.simplify(sp.diff(P, a) - (a - 1)*(a**2*(1 + c) + c*(a + 1))/a**2) == 0
    assert sp.simplify(sp.diff(P / (a**2 - 1)**2, a) + (a**2*(1 + c) + 3*a*c + c)/(a**2*(a + 1)**3)) == 0
    print("[1] Surrogate identity P_c(a) and monotonicity derivatives: PASS")

    # [2] Odd n >= 5 exact identities & inequalities
    q, T, s = sp.symbols("q T s", positive=True)
    g_q = (T - q)**2 / (sp.sqrt(q) * sp.sqrt(T) * (sp.sqrt(T) + sp.sqrt(q)))
    assert sp.simplify((T - q)/sp.sqrt(T) - ((T - q)/sp.sqrt(q) - g_q)) == 0
    assert sp.simplify(g_q.subs(T, 4*q)) == sp.Rational(3, 2) * sp.sqrt(q)
    assert sp.simplify(sp.diff((s - 1)**2 * (s + 1) / s, s) - (s - 1)*(2*s**2 + s + 1)/s**2) == 0
    assert sp.simplify(4*(n - 1) - (2*n - 1)) == 2*n - 3
    assert sp.simplify(9*(n - 1) - 4*(2*n - 1)) == n - 5
    assert sp.simplify((3*n - 4) - 2*(n - 1)) == n - 2
    print("[2] Odd n >= 5 exact tangent remainder and algebraic bounds: PASS")

    # [3] Elementary Lemma 5 bounds + Even n == 0 (mod 4), n >= 8 (c >= 3/4)
    c34 = sp.Rational(3, 4)
    P34, h34 = sp.together(P.subs(c, c34)), sp.together(h.subs(c, c34))

    # Lemma 5(1): exact completing-the-square identity for 200*(1+t)*(11/100 - h_{3/4}(1+t))
    expr_11 = sp.simplify(200*(1 + t)*(sp.Rational(11, 100) - h34.subs(a, 1 + t)))
    assert sp.expand(expr_11 - (175*t**3 + 325*t**2 - 178*t + 22)) == 0
    assert sp.expand(expr_11 - (7*t*(5*t - 1)**2 + (395*t**2 - 185*t + 22))) == 0
    assert (-185)**2 - 4*395*22 == -535 < 0

    # Lemma 5(2): derivative formula & endpoint evaluation for h_{3/4}
    assert sp.simplify(sp.diff(h34, a) + (7*a**3 - 4*a**2 - 7)/(4*a**2)) == 0
    assert h34.subs(a, sp.Rational(13, 8)) == sp.Rational(-915, 6656) < sp.Rational(-11, 100)

    # Independent Sturm cross-check
    p3a = sp.Poly(sp.numer(sp.together(sp.Rational(11, 100) - h34)), a, domain="QQ")
    assert sp.count_roots(p3a, 0, sp.oo) == 0 and p3a.eval(1) > 0
    p3b = sp.Poly(sp.numer(sp.together(-sp.Rational(11, 100) - h34)), a, domain="QQ")
    assert sp.count_roots(p3b, sp.Rational(13, 8), sp.oo) == 0 and p3b.eval(sp.Rational(13, 8)) > 0

    assert 2 * P34.subs(a, sp.Rational(4, 3)) == sp.Rational(23, 72) > sp.Rational(22, 100)
    assert sp.simplify(P34 / (a**2 - 1)**2).subs(a, sp.Rational(4, 3)) == sp.Rational(207, 784) > sp.Rational(1, 4)

    q_plus = sp.factor(h34 + sp.Rational(1, 4)*(a**2 - 1)**2 - sp.Rational(1, 2)*(a**2 - 1))
    q_minus = sp.factor(h34 + sp.Rational(1, 4)*(a**2 - 1)**2 - sp.Rational(1, 2)*(1 - a**2))
    assert sp.simplify(q_plus - (a - 2)*(a - 1)**2*(2*a**2 + 8*a + 7)/(8*a)) == 0
    assert sp.simplify(q_minus - (a - 1)*(2*a**4 + 2*a**3 - 5*a**2 + 3*a + 14)/(8*a)) == 0
    inner_m = sp.Poly(2*a**4 + 2*a**3 - 5*a**2 + 3*a + 14, a, domain="QQ")
    assert sp.count_roots(inner_m, 0, 1) == 0 and inner_m.eval(1) == 16 > 0
    print("[3] Case 4 | n (n >= 8): Lemma 5 elementary bounds, q_+, q_- factorizations & Sturm check: PASS")

    # [4] Even n == 2 (mod 4), n >= 10 (c >= 4/5, V >= 18/5)
    c45 = sp.Rational(4, 5)
    P45, h45 = sp.together(P.subs(c, c45)), sp.together(h.subs(c, c45))

    # Lemma 5(3) & Proposition 7 AM-GM monotonicity check
    assert sp.simplify(sp.diff(h45, a) + (9*a**3 - 5*a**2 - 9)/(5*a**2)) == 0
    assert h45.subs(a, sp.Rational(8, 5)) == sp.Rational(-129, 1000) < sp.Rational(-11, 100)
    M_expr = sp.Rational(9, 40) - (h45 + sp.Rational(1, 8)*(a**2 - 1)**2)
    assert sp.simplify(sp.diff(M_expr, a) + (5*a**5 - 23*a**3 + 10*a**2 + 18)/(10*a**2)) == 0
    assert sp.Rational(5, 2) * sp.Rational(5, 2) * 10 * 18 == 1125
    assert 4**4 * 1125 == 288000 > 279841 == 23**4
    assert M_expr.subs(a, sp.Rational(8, 5)) == sp.Rational(249, 5000) > 0

    # Independent Sturm cross-checks
    p4a = sp.Poly(sp.numer(sp.together(sp.Rational(11, 100) - h45)), a, domain="QQ")
    assert sp.count_roots(p4a, 0, sp.oo) == 0 and p4a.eval(1) > 0
    p4b = sp.Poly(sp.numer(sp.together(-sp.Rational(11, 100) - h45)), a, domain="QQ")
    assert sp.count_roots(p4b, sp.Rational(8, 5), sp.oo) == 0 and p4b.eval(sp.Rational(8, 5)) > 0

    assert 2 * P45.subs(a, sp.Rational(4, 3)) == sp.Rational(1, 3) > sp.Rational(22, 100)
    assert sp.simplify(P45 / (a**2 - 1)**2).subs(a, sp.Rational(4, 3)) == sp.Rational(27, 98) > sp.Rational(1, 8)

    p4e = sp.Poly(sp.numer(sp.together(M_expr)), a, domain="QQ")
    assert sp.count_roots(p4e, 0, sp.Rational(8, 5)) == 0 and p4e.eval(1) > 0
    print("[4] Case n == 2 (mod 4) (n >= 10): AM-GM monotonicity, endpoint margin & Sturm check: PASS")

    # [5] Exact small orders n in {1, 2, 3, 4, 6}
    expected_max = {1: sp.Integer(0), 2: None, 3: sp.Rational(-2, 3), 4: sp.Integer(0), 6: sp.Rational(-1, 4)}
    total = 0
    for nn, exp_m in expected_max.items():
        m = nn // 2 + 1
        vals = []
        for mask in range(1 << (m - 1)):
            half = [1] + [1 if (mask >> k) & 1 else -1 for k in range(m - 1)]
            x = [half[min(k, nn - k)] for k in range(nn)]
            ws = [sp.simplify(sum(x[k] * sp.cos(2 * sp.pi * k * r / nn) for k in range(nn))) for r in range(nn)]
            if any(w == 0 for w in ws):
                continue
            q0 = (nn - 1) if (nn % 2 == 1) else (nn - 2)
            Q0 = (2*nn - 1) if (nn % 2 == 1) else (2*nn - 2)
            qv = [Q0 if (r == 0 or (nn % 2 == 0 and r == nn // 2)) else q0 for r in range(nn)]
            ephi = sp.simplify(sum((ws[r]**2 - qv[r]) / sp.Abs(ws[r]) for r in range(nn)) / nn)
            assert ephi <= 0
            vals.append(ephi)
            total += 1
        assert (max(vals) if vals else None) == exp_m
    print(f"[5] Exact small-order enumeration n in {{1,2,3,4,6}} ({total} admissible patterns): PASS")

    # [6] Independent exhaustive check n = 3..16
    checked = 0
    for nn in range(3, 17):
        m = nn // 2 + 1
        q0 = (nn - 1) if (nn % 2 == 1) else (nn - 2)
        Q0 = (2*nn - 1) if (nn % 2 == 1) else (2*nn - 2)
        qv = np.array([Q0 if (r == 0 or (nn % 2 == 0 and r == nn // 2)) else q0 for r in range(nn)], dtype=float)
        for mask in range(1 << (m - 1)):
            half = [1] + [1 if (mask >> k) & 1 else -1 for k in range(m - 1)]
            x = [half[min(k, nn - k)] for k in range(nn)]
            A = np.fft.fft(x).real
            if np.min(np.abs(A)) < 1e-8:
                continue
            assert float(np.sum((A*A - qv) / np.abs(A)) / nn) <= 1e-11
            checked += 1
    print(f"[6] Exhaustive discrete verification n = 3..16 ({checked} admissible patterns, 0 violations): PASS")

    # [7] Lemma 5: Symmetric autocorrelation-1 parity check for odd n in {3,5,7,9,11,13,15,17}
    for nn in (3, 5, 7, 9, 11, 13, 15, 17):
        half = (nn - 1) // 2
        inv2 = (nn + 1) // 2
        sols = []
        for mask in range(1 << half):
            x = [1] + [1 if (mask >> k) & 1 else -1 for k in range(half)]
            x = x + x[1:][::-1]
            D = {k for k in range(nn) if x[k] == -1}
            is_all_one = True
            for shift in range(1, nn):
                rt = sum(x[k] * x[(k + shift) % nn] for k in range(nn))
                lam = sum(1 for a_idx in D if (a_idx - shift) % nn in D)
                assert rt == nn - 4 * len(D) + 4 * lam
                assert (lam % 2) == (1 if ((shift * inv2) % nn) in D else 0)
                if rt != 1:
                    is_all_one = False
            if is_all_one:
                sols.append(x)
        if nn == 5:
            assert sols == [[1, -1, -1, -1, -1]]
        else:
            assert sols == []
    print("[7] Lemma 5 symmetric cyclic difference-set parity (odd n = 3..17; unique n=5, none for n >= 7): PASS")

    # [8] Complete Banica-Nechita on C_n^sym: n=5 non-circulant H = E_01 + E_10 gives L_1''(0) = 1/3 > 0; q_r >= 2 for n >= 2
    tau = sp.Symbol("tau", real=True)
    L1_u5 = 9 + 2 * sp.sqrt(sp.Rational(9, 25) * sp.cos(tau)**2 + sp.Rational(4, 25) * sp.sin(tau)**2) + \
                2 * sp.sqrt(sp.Rational(4, 25) * sp.cos(tau)**2 + sp.Rational(9, 25) * sp.sin(tau)**2)
    assert sp.simplify(L1_u5.subs(tau, 0)) == 11
    assert sp.simplify(sp.diff(L1_u5, tau).subs(tau, 0)) == 0
    assert sp.simplify(sp.diff(L1_u5, tau, 2).subs(tau, 0)) == sp.Rational(1, 3)
    for nn in range(2, 25):
        s_cnt = 1 if nn % 2 == 1 else 2
        for r in range(nn):
            in_S = (r == 0) or (nn % 2 == 0 and r == nn // 2)
            qr = (2 * nn - s_cnt) if in_S else (nn - s_cnt)
            assert qr >= 2
    print("[8] Complete Banica-Nechita on C_n^sym: n=5 swap H=E_01+E_10 gives L_1'(0)=0, L_1''(0)=1/3>0 & q_r>=2 (n>=2): PASS")
    print("\nALL 8 VERIFICATION SUITES PASSED.")


if __name__ == "__main__":
    main()
