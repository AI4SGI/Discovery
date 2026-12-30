#!/usr/bin/env python3
"""
Deterministic, 100% lossless SAT/DRAT encoder for the exact genus theorem:
    g(C_31) = 14   (i.e. F <= 98 for every orientable embedding of C_31)
where C_31 = Cay(Z_31, {1, 2, 4, 8, 15, 16, 23, 27, 29, 30}).

Self-contained zero-dependency Python 3 encoder supporting:
  - Lemma 0 (`L0_prism_3a4b`): every 10-cycle on N(v) ~= C_5 [] K_2 satisfies 3a_v + 4b_v <= 32.
  - Theorem 1 (`T1_t93_*`): no orientable rotation system has t >= 93 facial triangles (sharp: t_max = 92).
      * `T1_t93_all_nv_ge1`: all 31 vertices have n_v >= 1 (forces n_v == 1 everywhere, WLOG dart (0->1) non-tri).
      * `T1_t93_n0_v2_none` and `T1_t93_n0_v2_01`..`T1_t93_n0_v2_30`: vertex 0 has unique n_0=0 umbrella ham0,
        partitioned tautologically by minimum v2 in {1..30} with n_{v2}=0 (or none).
  - Theorem 2 (`T2_t92_q6_*`): no orientable embedding has t >= 92 and q >= 6 (rules out [4^7,6] and [4^6,5^2]).
  - Theorem 3 (`T3_t91_q8_*`): no orientable embedding has t >= 91 and q >= 8 (rules out [4^8,5]).
  - Theorem 4 (`T4_t90_q10_*`): no orientable embedding has t >= 90 and q >= 10 (rules out [4^10]).
      Each of Theorems 2, 3, 4 is partitioned exhaustively into:
      * Branch B (`*_n01_orb00`..`*_n01_orb13`): all vertices have n_v >= 1, WLOG vertex 0 has n_0 = 1 in one
        of the 14 exact Stab(0) x {rev} orbits of 9-edge Hamiltonian paths of C_5 [] K_2.
      * Branch A (`*_n0_v2_none`, `*_n0_v2_01`..`*_n0_v2_30`): vertex 0 has unique n_0 = 0 umbrella ham0,
        partitioned tautologically by minimum v2 in {1..30} with n_{v2} = 0 (or none).
      Optional tautological sub-splits for any hard case:
      * `_v3_none` / `_v3_XX`: minimum v3 > v2 with n_{v3} = 0 (or none).
      * `_d1_XX`: minimum non-fixed outgoing dart index j at vertex 1 with u_{(1 -> 1+S[j])} = 1 (when n_1 >= 1).
"""

import argparse
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

N = 31
# S[0..4] = H = <2> = {1,2,4,8,16}; S[5..9] = -H = {30,29,27,23,15}
S = [1, 2, 4, 8, 16, 30, 29, 27, 23, 15]
S_SET = set(S)
POS_S = {s: i for i, s in enumerate(S)}
ADJ_P = {i: [j for j in range(10) if i != j and (S[j] - S[i]) % N in S_SET] for i in range(10)}

# Canonical Hamiltonian cycle of C_5 [] K_2 at vertex 0:
# 0(1) -> 1(2) -> 2(4) -> 3(8) -> 4(16) -> 9(15=-16) -> 8(23=-8) -> 7(27=-4) -> 6(29=-2) -> 5(30=-1) -> 0(1)
HAM0 = [0, 1, 2, 3, 4, 9, 8, 7, 6, 5]


def enum_simple_cycles(L: int):
    walks = set()
    def dfs(path, used_v):
        if len(path) == L:
            u, v = path[-1], path[0]
            if (v - u) % N in S_SET and v != path[-2] and path[1] != u:
                walks.add(min(tuple(path[i:] + path[:i]) for i in range(L)))
            return
        u = path[-1]
        for s in S:
            w = (u + s) % N
            if w in used_v:
                continue
            used_v.add(w)
            path.append(w)
            dfs(path, used_v)
            path.pop()
            used_v.remove(w)
    dfs([0], {0})
    all_w = set()
    for w in walks:
        for t in range(N):
            tw = tuple((x + t) % N for x in w)
            all_w.add(min(tw[i:] + tw[:i] for i in range(L)))
    return sorted(all_w)


def precompute_geometry():
    w3 = enum_simple_cycles(3)
    w4 = enum_simple_cycles(4)
    assert len(w3) == 310
    assert len(w4) == 1550

    short_cycles = []
    def find_sc(start, cur, path, vis):
        for nxt in ADJ_P[cur]:
            if nxt == start and 2 <= len(path) <= 9:
                short_cycles.append(tuple(path))
            elif nxt > start and nxt not in vis and len(path) < 9:
                vis.add(nxt)
                path.append(nxt)
                find_sc(start, nxt, path, vis)
                path.pop()
                vis.remove(nxt)
    for i in range(10):
        find_sc(i, i, [i], {i})
    assert len(short_cycles) == 109

    corner_tri = {}
    dart_tris = {}
    for idx, c in enumerate(w3):
        for k in range(3):
            u, v, w = c[k], c[(k + 1) % 3], c[(k + 2) % 3]
            corner_tri[(v, POS_S[(u - v) % N], POS_S[(w - v) % N])] = idx
            dart_tris.setdefault((u, v), []).append(idx)

    # Exact 20 symmetries in Stab(0) x {rev}
    syms = [([POS_S[(a * S[i]) % N] for i in range(10)], rev) for a in S for rev in (False, True)]

    def canon_edges(edges):
        return min(
            tuple(sorted((perm[i], perm[j]) if not rev else (perm[j], perm[i]) for i, j in edges))
            for perm, rev in syms
        )

    # Exact 14 orbits of 9-edge directed Hamiltonian paths of C_5 [] K_2
    paths9 = []
    def dfs_p9(path, vis):
        if len(path) == 10:
            paths9.append((tuple(path), frozenset((path[k], path[k + 1]) for k in range(9))))
            return
        for nxt in ADJ_P[path[-1]]:
            if nxt not in vis:
                vis.add(nxt)
                path.append(nxt)
                dfs_p9(path, vis)
                path.pop()
                vis.remove(nxt)
    for st in range(10):
        dfs_p9([st], {st})
    p9_reps = {}
    for path, edges in paths9:
        c = canon_edges(edges)
        if c not in p9_reps:
            p9_reps[c] = path
    reps14 = [p9_reps[k] for k in sorted(p9_reps.keys())]
    assert len(paths9) == 260
    assert len(reps14) == 14

    fixed_tris_0 = [corner_tri[(0, HAM0[k], HAM0[(k + 1) % 10])] for k in range(10)]

    # Exact 10 directed Hamiltonian cycles of C_5 [] K_2 (canonical sorted list)
    hams10 = []
    def dfs_h10(path, vis):
        if len(path) == 10:
            if path[0] in ADJ_P[path[-1]]:
                hams10.append(tuple(path))
            return
        for nxt in ADJ_P[path[-1]]:
            if nxt not in vis:
                vis.add(nxt); path.append(nxt); dfs_h10(path, vis); path.pop(); vis.remove(nxt)
    dfs_h10([0], {0})
    hams10.sort()
    assert len(hams10) == 10

    return {
        "w3": w3,
        "w4": w4,
        "short_cycles": short_cycles,
        "corner_tri": corner_tri,
        "dart_tris": dart_tris,
        "syms": syms,
        "canon_edges": canon_edges,
        "reps14": reps14,
        "fixed_tris_0": fixed_tris_0,
        "hams10": hams10,
    }


def add_sinz_le(lits, K, new_var, clauses):
    if K == 0:
        for li in lits:
            clauses.append([-li])
        return
    if K >= len(lits):
        return
    prev = [new_var() for _ in range(K)]
    clauses.append([-lits[0], prev[0]])
    for j in range(1, K):
        clauses.append([-prev[j]])
    for i in range(1, len(lits)):
        ui = lits[i]
        clauses.append([-ui, -prev[K - 1]])
        if i == len(lits) - 1:
            break
        cur = [new_var() for _ in range(K)]
        clauses.append([-ui, cur[0]])
        clauses.append([-prev[0], cur[0]])
        for j in range(1, K):
            clauses.append([-prev[j], cur[j]])
            clauses.append([-ui, -prev[j - 1], cur[j]])
        prev = cur


def add_sinz_ge_indicators(lits, Kmax, new_var, clauses):
    """Returns prev[0..Kmax-1] where sum(lits) >= j+1 => prev[j] = True."""
    prev = [new_var() for _ in range(Kmax)]
    clauses.append([-lits[0], prev[0]])
    for j in range(1, Kmax):
        clauses.append([-prev[j]])
    for i in range(1, len(lits)):
        li = lits[i]
        cur = [new_var() for _ in range(Kmax)]
        clauses.append([-li, cur[0]])
        clauses.append([-prev[0], cur[0]])
        for j in range(1, Kmax):
            clauses.append([-prev[j], cur[j]])
            clauses.append([-li, -prev[j - 1], cur[j]])
        prev = cur
    return prev


def encode_lemma0_prism(geo):
    """Lemma 0: No directed 10-cycle on {0..9} has 3a + 4b >= 33 (a>=9, b>=6, a>=7&b>=3, a>=6&b>=4, a>=5&b>=5)."""
    nv = [0]
    def new_var():
        nv[0] += 1
        return nv[0]
    clauses = []
    c = {(i, j): new_var() for i in range(10) for j in range(10) if i != j}
    for i in range(10):
        for lst in ([c[(i, j)] for j in range(10) if j != i], [c[(j, i)] for j in range(10) if j != i]):
            clauses.append(lst[:])
            for x in range(len(lst)):
                for y in range(x + 1, len(lst)):
                    clauses.append([-lst[x], -lst[y]])
    ge = [[None] * 10 for _ in range(10)]
    for i in range(1, 10):
        for k in range(2, 10):
            ge[i][k] = new_var()
        for k in range(3, 10):
            clauses.append([-ge[i][k], ge[i][k - 1]])
    for i in range(1, 10):
        for j in range(1, 10):
            if i == j:
                continue
            cv = c[(i, j)]
            clauses.append([-cv, ge[j][2]])
            clauses.append([-cv, -ge[i][9]])
            for k in range(2, 9):
                clauses.append([-cv, -ge[i][k], ge[j][k + 1]])

    a_lits = [c[(i, j)] for i in range(10) for j in ADJ_P[i] if (i < 5 and j < 5) or (i >= 5 and j >= 5)]
    b_lits = [c[(i, j)] for i in range(10) for j in ADJ_P[i] if not ((i < 5 and j < 5) or (i >= 5 and j >= 5))]

    # Reverse Sinz: prev[j] => sum(lits) >= j+1
    def seq_lb(lits, K):
        prev = [new_var() for _ in range(K)]
        clauses.append([-prev[0], lits[0]])
        for j in range(1, K):
            clauses.append([-prev[j]])
        for idx_l in range(1, len(lits)):
            li = lits[idx_l]
            cur = [new_var() for _ in range(K)]
            clauses.append([-cur[0], prev[0], li])
            for j in range(1, K):
                clauses.append([-cur[j], prev[j], li])
                clauses.append([-cur[j], prev[j], prev[j - 1]])
            prev = cur
        return prev

    sa = seq_lb(a_lits, 9)
    sb = seq_lb(b_lits, 6)
    f1, f2, f3, f4, f5 = [new_var() for _ in range(5)]
    clauses.append([f1, f2, f3, f4, f5])
    clauses.append([-f1, sa[8]])
    clauses.append([-f2, sb[5]])
    clauses.append([-f3, sa[6]]); clauses.append([-f3, sb[2]])
    clauses.append([-f4, sa[5]]); clauses.append([-f4, sb[3]])
    clauses.append([-f5, sa[4]]); clauses.append([-f5, sb[4]])
    return nv[0], clauses


def encode_t93_case(geo, mode, v2=None, v3=None):
    """
    Theorem 1: Triangle-only packing with sum(u_d) <= 31 (i.e. t >= 93).
      mode == 'all_nv_ge1': every vertex v has n_v >= 1 (forces n_v == 1 everywhere; WLOG dart (0->1) is non-tri).
      mode == 'n0_0': vertex 0 has unique n_0 = 0 umbrella HAM0, with optional lex-min v2 and v3 splits.
    """
    w3 = geo["w3"]
    short_cycles = geo["short_cycles"]
    corner_tri = geo["corner_tri"]
    dart_tris = geo["dart_tris"]
    fixed_tris_0 = geo["fixed_tris_0"]

    nv = [0]
    def new_var():
        nv[0] += 1
        return nv[0]
    clauses = []
    t_var = [new_var() for _ in range(len(w3))]

    if mode == "n0_0":
        for idx in fixed_tris_0:
            clauses.append([t_var[idx]])

    # Dart uniqueness (3 triangles per dart -> pairwise AtMostOne)
    for d, idxs in dart_tris.items():
        for a in range(len(idxs)):
            for b in range(a + 1, len(idxs)):
                clauses.append([-t_var[idxs[a]], -t_var[idxs[b]]])

    # Local pentagonal prism constraints + Lemma 0 (3a_v + 4b_v <= 32)
    for v in range(N):
        for i in range(10):
            outs = [t_var[corner_tri[(v, i, j)]] for j in ADJ_P[i]]
            ins = [t_var[corner_tri[(v, j, i)]] for j in ADJ_P[i]]
            for lst in (outs, ins):
                for a in range(len(lst)):
                    for b in range(a + 1, len(lst)):
                        clauses.append([-lst[a], -lst[b]])
        for cyc in short_cycles:
            L = len(cyc)
            clauses.append([-t_var[corner_tri[(v, cyc[k], cyc[(k + 1) % L])]] for k in range(L)])
        if not (mode == "n0_0" and v == 0):
            a_lits = [t_var[corner_tri[(v, i, j)]] for i in range(10) for j in ADJ_P[i] if (i < 5 and j < 5) or (i >= 5 and j >= 5)]
            b_lits = [t_var[corner_tri[(v, i, j)]] for i in range(10) for j in ADJ_P[i] if not ((i < 5 and j < 5) or (i >= 5 and j >= 5))]
            sa = add_sinz_ge_indicators(a_lits, 8, new_var, clauses)
            sb = add_sinz_ge_indicators(b_lits, 5, new_var, clauses)
            clauses.append([-sa[6], -sb[2]])
            clauses.append([-sa[5], -sb[3]])
            clauses.append([-sa[4], -sb[4]])

    v_order = [0] + S + [v for v in range(1, N) if v not in S_SET]
    u_all = []
    u_by_v = {v: [] for v in range(N)}
    for v in v_order:
        for s in S:
            w = (v + s) % N
            tfs = [t_var[idx] for idx in dart_tris[(v, w)]]
            uv = new_var()
            u_all.append(uv)
            u_by_v[v].append(uv)
            clauses.append(tfs + [uv])
            for tf in tfs:
                clauses.append([-uv, -tf])

    if mode == "all_nv_ge1":
        for v in range(N):
            us = u_by_v[v]
            clauses.append(us[:])
            for a in range(10):
                for b in range(a + 1, 10):
                    clauses.append([-us[a], -us[b]])
        # By Stab(0) transitivity on outgoing darts of vertex 0, WLOG dart (0 -> 1) is the unique non-tri dart at v=0.
        clauses.append([u_by_v[0][0]])
    elif mode == "n0_0":
        add_sinz_le(u_all, 31, new_var, clauses)
        if v2 is None:
            for v in range(1, N):
                clauses.append(u_by_v[v][:])
        else:
            for uv in u_by_v[v2]:
                clauses.append([-uv])
            for v in range(1, v2):
                clauses.append(u_by_v[v][:])
            if v3 == "none":
                for v in range(v2 + 1, N):
                    clauses.append(u_by_v[v][:])
            elif isinstance(v3, int):
                for uv in u_by_v[v3]:
                    clauses.append([-uv])
                for v in range(v2 + 1, v3):
                    clauses.append(u_by_v[v][:])
    else:
        raise ValueError(mode)
    return nv[0], clauses


def encode_tq_case(geo, u_max, r_max, mode, orb_idx=0, v2=None, h2=None, v3=None, d1_idx=None, extra_fixed=None):
    """
    Theorems 2, 3, 4: Exact rotation-system + W3/W4 face cover with:
      sum(u_d) <= u_max  (u_d = 1 iff dart d not on a facial 3-gon)
      sum(r_d) <= r_max  (r_d = 1 iff dart d not on a facial 3-gon or 4-gon)
    and exact single-10-cycle rotation system pi_v at every vertex v, with face-type preservation r_in <-> r_out!
      - Theorem 2 (t=92, q>=6): u_max=34, r_max=10
      - Theorem 3 (t=91, q>=8): u_max=37, r_max=5
      - Theorem 4 (t=90, q>=10): u_max=40, r_max=0
    """
    w3 = geo["w3"]
    w4 = geo["w4"]
    short_cycles = geo["short_cycles"]
    corner_tri = geo["corner_tri"]
    fixed_tris_0 = geo["fixed_tris_0"]
    reps14 = geo["reps14"]

    nv = [0]
    def new_var():
        nv[0] += 1
        return nv[0]
    clauses = []
    f3_v = [new_var() for _ in range(len(w3))]
    f4_v = [new_var() for _ in range(len(w4))]

    if extra_fixed is not None:
        tri_set, quad_set = extra_fixed
        for idx, c in enumerate(w3):
            clauses.append([f3_v[idx] if c in tri_set else -f3_v[idx]])
        for idx, c in enumerate(w4):
            clauses.append([f4_v[idx] if c in quad_set else -f4_v[idx]])

    dart_f3, dart_f4, corner_f = {}, {}, {}
    for idx, c in enumerate(w3):
        fv = f3_v[idx]
        for k in range(3):
            u, v, w = c[k], c[(k + 1) % 3], c[(k + 2) % 3]
            dart_f3.setdefault((u, v), []).append(fv)
            corner_f.setdefault((v, POS_S[(u - v) % N], POS_S[(w - v) % N]), []).append(fv)
    for idx, c in enumerate(w4):
        fv = f4_v[idx]
        for k in range(4):
            u, v, w = c[k], c[(k + 1) % 4], c[(k + 2) % 4]
            dart_f4.setdefault((u, v), []).append(fv)
            corner_f.setdefault((v, POS_S[(u - v) % N], POS_S[(w - v) % N]), []).append(fv)

    u_var, r_var = {}, {}
    v_order = [0] + S + [v for v in range(1, N) if v not in S_SET]
    u_all, r_all = [], []
    u_by_v = {v: [] for v in range(N)}
    for v in v_order:
        for s in S:
            w = (v + s) % N
            d = (v, w)
            tfs = dart_f3[d]
            qfs = dart_f4[d]
            all_fs = tfs + qfs
            # Ladder AtMostOne(all_fs)
            aux = [new_var() for _ in range(len(all_fs) - 1)]
            clauses.append([-all_fs[0], aux[0]])
            for k in range(1, len(all_fs) - 1):
                clauses.append([-all_fs[k], aux[k]])
                clauses.append([-aux[k - 1], aux[k]])
                clauses.append([-all_fs[k], -aux[k - 1]])
            clauses.append([-all_fs[-1], -aux[-1]])

            uv = new_var()
            u_var[d] = uv
            u_all.append(uv)
            u_by_v[v].append(uv)
            clauses.append(tfs + [uv])
            for tf in tfs:
                clauses.append([-uv, -tf])

            if r_max == 0:
                clauses.append(all_fs[:])
                r_var[d] = None
            else:
                rv = new_var()
                r_var[d] = rv
                r_all.append(rv)
                clauses.append(all_fs + [rv])
                for fv in all_fs:
                    clauses.append([-rv, -fv])

    add_sinz_le(u_all, u_max, new_var, clauses)
    if r_max > 0:
        add_sinz_le(r_all, r_max, new_var, clauses)

    if mode == "n0_0":
        for idx in fixed_tris_0:
            clauses.append([f3_v[idx]])
        if v2 == "all_none":
            pass  # unsplit (used for positive control!)
        elif v2 is None:
            for v in range(1, N):
                clauses.append(u_by_v[v][:])
            if d1_idx is not None:
                # Tautological split on vertex 1's first non-triangular outgoing dart (since n_1 >= 1!)
                # At vertex 1, darts u_by_v[1][0..9] satisfy AtLeastOne; assert u_by_v[1][d1_idx]=1 and u_by_v[1][k]=0 for k < d1_idx.
                clauses.append([u_by_v[1][d1_idx]])
                for k in range(d1_idx):
                    clauses.append([-u_by_v[1][k]])
        else:
            for uv in u_by_v[v2]:
                clauses.append([-uv])
            if h2 is not None:
                h_cyc = geo["hams10"][h2]
                for k in range(10):
                    clauses.append([f3_v[corner_tri[(v2, h_cyc[k], h_cyc[(k + 1) % 10])]]])
            for v in range(1, v2):
                clauses.append(u_by_v[v][:])
            if v3 == "none":
                for v in range(v2 + 1, N):
                    clauses.append(u_by_v[v][:])
            elif isinstance(v3, int):
                for uv in u_by_v[v3]:
                    clauses.append([-uv])
                for v in range(v2 + 1, v3):
                    clauses.append(u_by_v[v][:])
            if d1_idx is not None:
                # Split on first free non-tri dart at vertex w_split (if v2 != 1 use v=1 else v=2)
                w_sp = 1 if v2 != 1 else 2
                clauses.append([u_by_v[w_sp][d1_idx]])
                for k in range(d1_idx):
                    clauses.append([-u_by_v[w_sp][k]])
    elif mode == "n0_1":
        path0 = reps14[orb_idx]
        for k in range(9):
            clauses.append([f3_v[corner_tri[(0, path0[k], path0[k + 1])]]])
        for v in range(N):
            clauses.append(u_by_v[v][:])
        if r_max == 0:
            close_f4s = [fv for fv in corner_f.get((0, path0[9], path0[0]), []) if fv > len(w3)]
            clauses.append(close_f4s)
        if d1_idx is not None:
            # Tautological split on vertex 1's first non-triangular outgoing dart (guaranteed n_1 >= 1!)
            clauses.append([u_by_v[1][d1_idx]])
            for k in range(d1_idx):
                clauses.append([-u_by_v[1][k]])
    else:
        raise ValueError(mode)

    start_v = 1 if mode == "n0_0" else (1 if r_max == 0 else 0)
    for v in range(start_v, N):
        c_var = {}
        for i in range(10):
            for j in range(10):
                if i == j:
                    continue
                cv = new_var()
                c_var[(i, j)] = cv
                cfs = corner_f.get((v, i, j), [])
                for fv in cfs:
                    clauses.append([-fv, cv])
                if r_max == 0:
                    if not cfs:
                        clauses.append([-cv])
                    else:
                        clauses.append([-cv] + cfs)

        if mode == "n0_1" and v == 0 and r_max > 0:
            path0 = reps14[orb_idx]
            clauses.append([c_var[(path0[9], path0[0])]])

        if r_max > 0:
            for i in range(10):
                outs = [c_var[(i, j)] for j in range(10) if j != i]
                ins = [c_var[(j, i)] for j in range(10) if j != i]
                for lst in (outs, ins):
                    clauses.append(lst[:])
                    for a in range(len(lst)):
                        for b in range(a + 1, len(lst)):
                            clauses.append([-lst[a], -lst[b]])
            for i in range(10):
                rin = r_var[((v + S[i]) % N, v)]
                for j in range(10):
                    if i == j:
                        continue
                    rout = r_var[(v, (v + S[j]) % N)]
                    cv = c_var[(i, j)]
                    clauses.append([-cv, -rin, rout])
                    clauses.append([-cv, rin, -rout])

        if not (mode == "n0_1" and v == 0):
            ge = [[None] * 10 for _ in range(10)]
            for i in range(1, 10):
                for k in range(2, 10):
                    ge[i][k] = new_var()
                for k in range(3, 10):
                    clauses.append([-ge[i][k], ge[i][k - 1]])
            for i in range(1, 10):
                for j in range(1, 10):
                    if i == j:
                        continue
                    cv = c_var[(i, j)]
                    clauses.append([-cv, ge[j][2]])
                    clauses.append([-cv, -ge[i][9]])
                    for k in range(2, 9):
                        clauses.append([-cv, -ge[i][k], ge[j][k + 1]])
            for cyc in short_cycles:
                L = len(cyc)
                clauses.append([-c_var[(cyc[k], cyc[(k + 1) % L])] for k in range(L)])
            a_lits = [c_var[(i, j)] for i in range(10) for j in ADJ_P[i] if (i < 5 and j < 5) or (i >= 5 and j >= 5)]
            b_lits = [c_var[(i, j)] for i in range(10) for j in ADJ_P[i] if not ((i < 5 and j < 5) or (i >= 5 and j >= 5))]
            sa = add_sinz_ge_indicators(a_lits, 8, new_var, clauses)
            sb = add_sinz_ge_indicators(b_lits, 5, new_var, clauses)
            clauses.append([-sa[6], -sb[2]])
            clauses.append([-sa[5], -sb[3]])
            clauses.append([-sa[4], -sb[4]])

    return nv[0], clauses


def parse_case_id(case_id: str):
    """Parse structured case_id into encoder arguments."""
    if case_id == "L0_prism_3a4b":
        return ("L0", {})
    if case_id == "T1_t93_all_nv_ge1":
        return ("T1", {"mode": "all_nv_ge1"})
    if case_id.startswith("T1_t93_n0_v2_"):
        rest = case_id[len("T1_t93_n0_v2_"):]
        parts = rest.split("_v3_")
        v2 = None if parts[0] == "none" else int(parts[0])
        v3 = None
        if len(parts) == 2:
            v3 = "none" if parts[1] == "none" else int(parts[1])
        return ("T1", {"mode": "n0_0", "v2": v2, "v3": v3})

    spec_map = {
        "T2_t92_q6": (34, 10),
        "T3_t91_q8": (37, 5),
        "T4_t90_q10": (40, 0),
    }
    for prefix, (u_max, r_max) in spec_map.items():
        if case_id.startswith(prefix + "_"):
            tail = case_id[len(prefix) + 1:]
            if tail.startswith("n01_orb"):
                rest = tail[len("n01_orb"):]
                d1_idx = None
                if "_d1_" in rest:
                    rest, d1s = rest.split("_d1_")
                    d1_idx = int(d1s)
                orb_idx = int(rest)
                return ("TQ", {"u_max": u_max, "r_max": r_max, "mode": "n0_1", "orb_idx": orb_idx, "d1_idx": d1_idx})
            if tail.startswith("n0_v2_"):
                rest = tail[len("n0_v2_"):]
                d1_idx = None
                if "_d1_" in rest:
                    rest, d1s = rest.split("_d1_")
                    d1_idx = int(d1s)
                v3 = None
                if "_v3_" in rest:
                    rest, v3s = rest.split("_v3_")
                    v3 = "none" if v3s == "none" else int(v3s)
                h2 = None
                if "_h2_" in rest:
                    rest, h2s = rest.split("_h2_")
                    h2 = int(h2s)
                v2 = None if rest == "none" else int(rest)
                return ("TQ", {"u_max": u_max, "r_max": r_max, "mode": "n0_0", "v2": v2, "h2": h2, "v3": v3, "d1_idx": d1_idx})
    raise ValueError(f"Unknown case_id: {case_id}")


def list_base_cases():
    cases = ["L0_prism_3a4b", "T1_t93_all_nv_ge1", "T1_t93_n0_v2_none"]
    cases += [f"T1_t93_n0_v2_{v2:02d}" for v2 in range(1, 31)]
    for prefix in ("T2_t92_q6", "T3_t91_q8", "T4_t90_q10"):
        cases += [f"{prefix}_n01_orb{o:02d}" for o in range(14)]
        cases.append(f"{prefix}_n0_v2_none")
        cases += [f"{prefix}_n0_v2_{v2:02d}" for v2 in range(1, 31)]
    return cases


def write_cnf(path: str, nvars: int, clauses):
    with open(path, "w", encoding="ascii", newline="\n") as f:
        f.write(f"p cnf {nvars} {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")
    h = hashlib.sha256(Path(path).read_bytes()).hexdigest()
    return h


def verify_orbits(geo):
    # Verify every element of Stab(0) is a graph automorphism of C_31!
    for a in S:
        for v in range(N):
            for s in S:
                assert ((a * ((v + s) % N) - a * v) % N) in S_SET
    # Verify all 10 directed Hamiltonian cycles of C_5 [] K_2 form 1 orbit
    hams = []
    def dfs_ham(path, vis):
        if len(path) == 10:
            if path[0] in ADJ_P[path[-1]]:
                hams.append(frozenset((path[k], path[(k + 1) % 10]) for k in range(10)))
            return
        for nxt in ADJ_P[path[-1]]:
            if nxt not in vis:
                vis.add(nxt); path.append(nxt); dfs_ham(path, vis); path.pop(); vis.remove(nxt)
    dfs_ham([0], {0})
    ham_orbs = {geo["canon_edges"](e) for e in hams}
    assert len(hams) == 10 and len(ham_orbs) == 1
    assert len(geo["reps14"]) == 14
    print(f"ORBIT_VERIFY_OK: |Stab(0)x{{rev}}|=20, n_0=0: {len(hams)} cycles -> {len(ham_orbs)} orbit; n_0=1: 260 paths -> 14 orbits.")


def run_sanity_check(geo, g14_path: str, cadical_path: str):
    d = json.loads(Path(g14_path).read_text())
    rot = d["solution"]["rotations"]
    pi_orig = {int(k): list(map(int, v)) for k, v in rot.items()} if isinstance(rot, dict) else {i: list(map(int, v)) for i, v in enumerate(rot)}
    # Shift v=10 -> 0 and reverse (maps v=10 onto canonical HAM0!)
    pi = {(v - 10) % N: [(u - 10) % N for u in reversed(cyc)] for v, cyc in pi_orig.items()}
    nxt = {(u, v): (v, cyc[(idx + 1) % 10]) for v, cyc in pi.items() for idx, u in enumerate(cyc)}
    vis, faces = set(), []
    for dart in nxt:
        if dart in vis: continue
        f, cur = [], dart
        while cur not in vis: vis.add(cur); f.append(cur[0]); cur = nxt[cur]
        faces.append(f)
    tri_set = {min(tuple(f[i:] + f[:i]) for i in range(3)) for f in faces if len(f) == 3}
    quad_set = {min(tuple(f[i:] + f[:i]) for i in range(4)) for f in faces if len(f) == 4}
    assert len(tri_set) == 85 and len(quad_set) == 12
    nvars, clauses = encode_tq_case(geo, u_max=55, r_max=7, mode="n0_0", v2="all_none", extra_fixed=(tri_set, quad_set))
    tmp_cnf = "/tmp/c31_pos_control_check.cnf"
    write_cnf(tmp_cnf, nvars, clauses)
    env = os.environ.copy()
    if "verifiers/tools" in cadical_path:
        env["LD_LIBRARY_PATH"] = os.path.dirname(cadical_path) + "/lib:" + env.get("LD_LIBRARY_PATH", "")
    p = subprocess.run([cadical_path, "-q", tmp_cnf], env=env, capture_output=True)
    assert p.returncode == 10, f"Positive control FAILED! rc={p.returncode}"
    print(f"POSITIVE_CONTROL_OK: g=14 (t=85, q=12, r=7) -> SAT (rc=10, vars={nvars}, clauses={len(clauses)})!")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--case", type=str)
    ap.add_argument("--out", type=str)
    ap.add_argument("--list-cases", action="store_true")
    ap.add_argument("--verify-orbits", action="store_true")
    ap.add_argument("--sanity-check", nargs=2, metavar=("G14_TXT", "CADICAL"))
    args = ap.parse_args()

    geo = precompute_geometry()
    if args.list_cases:
        cs = list_base_cases()
        for c in cs:
            print(c)
        print(f"# TOTAL_BASE_CASES={len(cs)}", file=sys.stderr)
        return
    if args.verify_orbits:
        verify_orbits(geo)
        return
    if args.sanity_check:
        verify_orbits(geo)
        run_sanity_check(geo, args.sanity_check[0], args.sanity_check[1])
        return
    if args.case and args.out:
        kind, kw = parse_case_id(args.case)
        if kind == "L0":
            nvars, clauses = encode_lemma0_prism(geo)
        elif kind == "T1":
            nvars, clauses = encode_t93_case(geo, **kw)
        elif kind == "TQ":
            nvars, clauses = encode_tq_case(geo, **kw)
        else:
            raise ValueError(kind)
        sha = write_cnf(args.out, nvars, clauses)
        print(json.dumps({"case": args.case, "vars": nvars, "clauses": len(clauses), "cnf_sha256": sha}))
        return
    ap.print_help()


if __name__ == "__main__":
    main()
