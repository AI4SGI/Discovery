#!/usr/bin/env python3
"""
Self-contained exact symbolic verification for:
"A Counterexample to Simplicity of Prime-Length Cyclic Roots".

All algebraic identities (irreducibility of f_13, unit inverses, cyclic 13-root
equations, order-6 Galois orbit phi(t)=b(t), 3-variable reduction C_1, C_2, C_4,
exact 12x12 logarithmic Jacobian rank 10 / corank 2, canonical kernel basis
{E^(1), E^(2)}, exact Lyapunov-Schmidt resultant Res(Q_1, Q_2) != 0 in K
certifying isolatedness and exact local intersection multiplicity 4, and
IVT/Sturm root counts for the unit-torus and non-Butson proof) are verified
via exact arithmetic over Q[t]/(f_13(t)).
"""

import sympy as sp
import mpmath as mp

t = sp.Symbol("t")
u = sp.Symbol("u")

F13_COEFFS = [1, 1, -12, -12, 14, 1, 1, 1, 14, -12, -12, 1, 1]
B_DEN = 3555
B_COEFFS = [11171, -28839, -65418, 59043, -293, 9850, -18215, 64627, -34482, -49698, 2916, 4091]
C_DEN = 1185
C_COEFFS = [-3861, 5578, 26148, -21010, 1142, -5266, 10146, -24503, 9571, 17881, -816, -1462]

# Canonical K-basis E^(1) (E1_1 = 1, E1_2 = 0) and E^(2) (E2_1 = 0, E2_2 = 1) of ker J(x)
E1_SPEC = {
    3: (3555, [-259710, 208546, 2600210, -1951943, 231626, -672804, 1039889, -2223189, 719366, 1600357, -61405, -130544]),
    4: (395,  [-34060, 31551, 348325, -263148, 29381, -89489, 137739, -299269, 99986, 216412, -8530, -17664]),
    5: (3555, [-328410, 277108, 3291350, -2472764, 278528, -843687, 1313057, -2825532, 925223, 2035426, -78970, -166052]),
    6: (711,  [17373, -21749, -184018, 140635, -12982, 46485, -70312, 159957, -57853, -117008, 4928, 9565]),
}
E2_SPEC = {
    3: (3555, [328410, -277108, -3291350, 2472764, -278528, 843687, -1313057, 2825532, -925223, -2035426, 78970, 166052]),
    4: (3555, [391875, -362648, -3966850, 2989759, -327088, 1016802, -1566007, 3410757, -1141978, -2465861, 97415, 201262]),
    5: (3555, [414405, -365339, -4158085, 3129997, -344164, 1063251, -1651966, 3575646, -1184449, -2580008, 101075, 210526]),
    6: (395,  [-11810, 13364, 126385, -96082, 9764, -32556, 48856, -108951, 38424, 79548, -3275, -6501]),
}


def make_poly(coeffs, den, f_poly):
    expr = sum(sp.Rational(c, den) * (t ** i) for i, c in enumerate(coeffs))
    return sp.rem(sp.Poly(expr, t, domain="QQ"), f_poly)


def k_mul(p1, p2, f_poly):
    return sp.rem(p1 * p2, f_poly)


def k_inv(p, f_poly):
    s, _, g = sp.gcdex(p, f_poly)
    assert g.degree() == 0 and g != 0
    return sp.rem(s * sp.Poly(1 / g.LC(), t, domain="QQ"), f_poly)


def k_sub_inv(p, t_inv, f_poly):
    res = sp.Poly(0, t, domain="QQ")
    cur = sp.Poly(1, t, domain="QQ")
    for coeff in p.all_coeffs()[::-1]:
        if coeff != 0:
            res = res + sp.Poly(coeff, t, domain="QQ") * cur
        cur = k_mul(cur, t_inv, f_poly)
    return sp.rem(res, f_poly)


def k_comp(p, q, f_poly):
    res = sp.Poly(0, t, domain="QQ")
    cur = sp.Poly(1, t, domain="QQ")
    for coeff in p.all_coeffs()[::-1]:
        if coeff != 0:
            res = res + sp.Poly(coeff, t, domain="QQ") * cur
        cur = k_mul(cur, q, f_poly)
    return sp.rem(res, f_poly)


def nullspace_over_K(mat, f_poly):
    zero = sp.Poly(0, t, domain="QQ")
    one = sp.Poly(1, t, domain="QQ")
    m, n = len(mat), len(mat[0])
    M = [[sp.rem(cell, f_poly) for cell in row] for row in mat]
    piv_cols = []
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if M[i][c] != zero), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv_p = k_inv(M[r][c], f_poly)
        M[r] = [k_mul(val, inv_p, f_poly) for val in M[r]]
        for i in range(m):
            if i != r and M[i][c] != zero:
                fac = M[i][c]
                M[i] = [sp.rem(M[i][j] - k_mul(fac, M[r][j], f_poly), f_poly) for j in range(n)]
        piv_cols.append(c)
        r += 1
        if r == m:
            break
    free_cols = [c for c in range(n) if c not in piv_cols]
    basis = []
    for fc in free_cols:
        vec = [zero] * n
        vec[fc] = one
        for row_idx, pc in enumerate(piv_cols):
            vec[pc] = sp.rem(-M[row_idx][fc], f_poly)
        basis.append(vec)
    return basis


def gauss_rank_over_K(mat, f_poly):
    zero = sp.Poly(0, t, domain="QQ")
    M = [[sp.rem(cell, f_poly) for cell in row] for row in mat]
    m, n = len(M), len(M[0])
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if M[i][c] != zero), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv_p = k_inv(M[r][c], f_poly)
        M[r] = [k_mul(val, inv_p, f_poly) for val in M[r]]
        for i in range(m):
            if i != r and M[i][c] != zero:
                fac = M[i][c]
                M[i] = [sp.rem(M[i][j] - k_mul(fac, M[r][j], f_poly), f_poly) for j in range(n)]
        r += 1
        if r == m:
            break
    return r


def main():
    f_expr = sum(sp.Integer(c) * (t ** i) for i, c in enumerate(F13_COEFFS))
    f_poly = sp.Poly(f_expr, t, domain="QQ")
    one = sp.Poly(1, t, domain="QQ")
    zero = sp.Poly(0, t, domain="QQ")

    # [1] Field irreducibility and palindromicity
    assert f_poly.degree() == 12 and f_poly.LC() == 1
    assert F13_COEFFS == F13_COEFFS[::-1]
    assert f_poly.is_irreducible
    print("[1] f_13(t) monic, degree 12, palindromic, irreducible over Q: PASS")

    # [2] Trace polynomial g(u), elementary IVT sign-change values, and Sturm cross-check
    g_expr = u**6 + u**5 - 18*u**4 - 17*u**3 + 71*u**2 + 42*u - 53
    assert sp.Poly(sp.expand(t**6 * g_expr.subs(u, t + 1 / t)), t, domain="QQ") == f_poly
    g_poly = sp.Poly(g_expr, u, domain="QQ")
    assert g_poly.is_irreducible
    ivt_expected = [(-4, 467), (-3, -53), (-2, 27), (0, -53), (1, 27), (2, -13), (4, 675)]
    for pt, val in ivt_expected:
        assert g_poly.eval(pt) == val
    assert sp.count_roots(g_poly) == 6 and sp.count_roots(g_poly, -2, 2) == 3
    print("[2] g(u) IVT integer evaluations (6 sign changes) & Sturm cross-check: PASS")

    # [3] Build point x in K^13 and verify reciprocals & cyclic-13 equations
    t_poly = sp.Poly(t, t, domain="QQ")
    b_poly = make_poly(B_COEFFS, B_DEN, f_poly)
    c_poly = make_poly(C_COEFFS, C_DEN, f_poly)
    t_inv = k_inv(t_poly, f_poly)
    t_inv_expected = sp.Poly(-t**11 - t**10 + 12*t**9 + 12*t**8 - 14*t**7 - t**6 - t**5 - t**4 - 14*t**3 + 12*t**2 + 12*t - 1, t, domain="QQ")
    assert t_inv == t_inv_expected
    b_inv = k_inv(b_poly, f_poly)
    c_inv = k_inv(c_poly, f_poly)

    U = [one, t_poly, b_poly, b_inv, c_poly, t_inv, c_inv]
    U = U + U[1:][::-1]
    V = [k_inv(xj, f_poly) for xj in U]

    assert all(U[(13 - j) % 13] == U[j] for j in range(13))
    assert all(U[(5 * j) % 13] == V[j] for j in range(13))
    assert all(k_sub_inv(U[j], t_inv, f_poly) == V[j] for j in range(13))
    for s in range(1, 13):
        cs = zero
        for j in range(13):
            cs = cs + k_mul(U[(j + s) % 13], V[j], f_poly)
        assert sp.rem(cs, f_poly) == zero
    print("[3] All 12 cyclic-13 equations C_s(x)=0 and even/quarter-turn/Galois symmetries in K: PASS")

    # [4] Order-6 Galois automorphism phi(t) = b(t) and 3-variable symmetry reduction (C_1, C_2, C_4)
    assert k_comp(f_poly, b_poly, f_poly) == zero
    phi_pows = [t_poly]
    for _ in range(6):
        phi_pows.append(k_comp(phi_pows[-1], b_poly, f_poly))
    assert phi_pows == [t_poly, b_poly, c_poly, t_inv, b_inv, c_inv, t_poly]
    for k in range(6):
        j = pow(2, k, 13)
        assert U[j] == phi_pows[k] and U[13 - j] == phi_pows[k]
    ts, bs, cs_sym = sp.symbols("ts bs cs_sym")
    X_sym = [sp.Integer(1), ts, bs, 1 / bs, cs_sym, 1 / ts, 1 / cs_sym]
    X_sym = X_sym + X_sym[1:][::-1]
    C_red = {s: sp.simplify(sum(X_sym[(j + s) % 13] / X_sym[j] for j in range(13))) for s in (1, 2, 4)}
    cyc_sub = {ts: bs, bs: cs_sym, cs_sym: 1 / ts}
    assert sp.simplify(C_red[1].subs(cyc_sub, simultaneous=True) - C_red[2]) == 0
    assert sp.simplify(C_red[2].subs(cyc_sub, simultaneous=True) - C_red[4]) == 0
    assert sp.simplify(C_red[4].subs(cyc_sub, simultaneous=True) - C_red[1]) == 0
    def eval_red_in_K(expr):
        num, den = sp.fraction(sp.together(expr))
        def eval_p(e):
            p = sp.Poly(e, ts, bs, cs_sym)
            res = zero
            for (i1, i2, i3), cf in p.terms():
                term = sp.Poly(cf, t, domain="QQ")
                for _ in range(i1):
                    term = k_mul(term, t_poly, f_poly)
                for _ in range(i2):
                    term = k_mul(term, b_poly, f_poly)
                for _ in range(i3):
                    term = k_mul(term, c_poly, f_poly)
                res = sp.rem(res + term, f_poly)
            return res
        return k_mul(eval_p(num), k_inv(eval_p(den), f_poly), f_poly)
    J3_K = [[eval_red_in_K(v * sp.diff(C_red[s], v)) for v in (ts, bs, cs_sym)] for s in (1, 2, 4)]
    assert gauss_rank_over_K(J3_K, f_poly) == 2
    print("[4] Order-6 Galois orbit phi(t)=b(t), 3-variable C_1->C_2->C_4 symmetry & rank-2 reduced Jacobian: PASS")

    # [5] Exact 12x12 logarithmic Jacobian rank = 10, corank = 2, canonical basis {E^(1), E^(2)}
    J = []
    for s in range(1, 13):
        row = []
        for k in range(1, 13):
            row.append(sp.rem(k_mul(U[k], V[(k - s) % 13], f_poly) - k_mul(U[(k + s) % 13], V[k], f_poly), f_poly))
        J.append(row)

    rk_J = gauss_rank_over_K(J, f_poly)
    assert rk_J == 10
    print(f"[5] Exact 12x12 logarithmic Jacobian over K: rank = {rk_J}, corank = {12 - rk_J}: PASS")

    def build_even_vec(v1, v2, spec):
        vec = [zero] * 13
        vec[1] = vec[12] = v1
        vec[2] = vec[11] = v2
        for j, (den, cs) in spec.items():
            p = make_poly(cs, den, f_poly)
            vec[j] = vec[13 - j] = p
        return vec

    E1 = build_even_vec(one, zero, E1_SPEC)
    E2 = build_even_vec(zero, one, E2_SPEC)
    assert E2[3] == sp.rem(-E1[5], f_poly)
    for name, E in [("E^(1)", E1), ("E^(2)", E2)]:
        for s_idx in range(12):
            val = zero
            for k_idx in range(12):
                val = val + k_mul(J[s_idx][k_idx], E[k_idx + 1], f_poly)
            assert sp.rem(val, f_poly) == zero, f"{name} failed J*E=0 at s={s_idx+1}"
    assert gauss_rank_over_K([E1[1:], E2[1:]], f_poly) == 2
    print("[6] Canonical kernel basis {E^(1), E^(2)} verified identically in K (and E^(2)_3 = -E^(1)_5): PASS")

    # [7] Exact Lyapunov-Schmidt quadratic obstruction over K: Res(Q_1, Q_2) != 0 => isolated, multiplicity = 4
    JT = [[J[r][c] for r in range(12)] for c in range(12)]
    L_basis = nullspace_over_K(JT, f_poly)
    assert len(L_basis) == 2
    Q_forms = []
    for Lvec in L_basis:
        q_aa = q_ab = q_bb = zero
        for s in range(1, 13):
            ls = Lvec[s - 1]
            if ls == zero:
                continue
            s_aa = s_ab = s_bb = zero
            for j in range(13):
                ratio = k_mul(U[(j + s) % 13], V[j], f_poly)
                d1 = sp.rem(E1[(j + s) % 13] - E1[j], f_poly)
                d2 = sp.rem(E2[(j + s) % 13] - E2[j], f_poly)
                s_aa = sp.rem(s_aa + k_mul(ratio, k_mul(d1, d1, f_poly), f_poly), f_poly)
                s_ab = sp.rem(s_ab + k_mul(ratio, sp.Poly(2, t, domain="QQ") * k_mul(d1, d2, f_poly), f_poly), f_poly)
                s_bb = sp.rem(s_bb + k_mul(ratio, k_mul(d2, d2, f_poly), f_poly), f_poly)
            q_aa = sp.rem(q_aa + k_mul(ls, s_aa, f_poly), f_poly)
            q_ab = sp.rem(q_ab + k_mul(ls, s_ab, f_poly), f_poly)
            q_bb = sp.rem(q_bb + k_mul(ls, s_bb, f_poly), f_poly)
        Q_forms.append((q_aa, q_ab, q_bb))
    a1, b1, c1 = Q_forms[0]
    a2, b2, c2 = Q_forms[1]
    t1 = sp.rem(k_mul(a1, c2, f_poly) - k_mul(a2, c1, f_poly), f_poly)
    t2 = sp.rem(k_mul(a1, b2, f_poly) - k_mul(a2, b1, f_poly), f_poly)
    t3 = sp.rem(k_mul(b1, c2, f_poly) - k_mul(b2, c1, f_poly), f_poly)
    res_Q = sp.rem(k_mul(t1, t1, f_poly) - k_mul(t2, t3, f_poly), f_poly)
    assert res_Q != zero
    norm_res = sp.Rational(sp.resultant(f_poly.as_expr(), res_Q.as_expr(), t))
    assert norm_res == (2**144) * (3**36) * (13**30)
    print("[7] Exact Lyapunov-Schmidt resultant Res(Q_1, Q_2) != 0 in K (norm = 2^144 * 3^36 * 13^30; exact multiplicity = 4): PASS")

    # [8] 60-digit Hadamard verification across all 6 unit-modulus roots
    mp.mp.dps = 60
    roots_mp = mp.polyroots([mp.mpf(c) for c in F13_COEFFS[::-1]], maxsteps=200, extraprec=40)
    unit_roots = [r for r in roots_mp if abs(abs(r) - 1) < mp.mpf("1e-40")]
    assert len(unit_roots) == 6
    max_u_err = mp.mpf(0)
    max_h_err = mp.mpf(0)
    for r in unit_roots:
        b_v = sum(mp.mpf(c) * (r ** i) for i, c in enumerate(B_COEFFS)) / B_DEN
        c_v = sum(mp.mpf(c) * (r ** i) for i, c in enumerate(C_COEFFS)) / C_DEN
        xs = [mp.mpf(1), r, b_v, 1 / b_v, c_v, 1 / r, 1 / c_v]
        xs = xs + xs[1:][::-1]
        for xj in xs:
            max_u_err = max(max_u_err, abs(abs(xj) - 1))
        for a in range(13):
            for b in range(13):
                ip = sum(xs[(k - a) % 13] * mp.conj(xs[(k - b) % 13]) for k in range(13))
                max_h_err = max(max_h_err, abs(ip - (mp.mpf(13) if a == b else mp.mpf(0))))
    assert max_u_err < mp.mpf("1e-45") and max_h_err < mp.mpf("1e-45")
    print(f"[8] 60-digit circulant Hadamard check: max||x_j|-1|={mp.nstr(max_u_err,3)}, max|HH*-13I|={mp.nstr(max_h_err,3)}: PASS")
    print("\nALL 8 VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
