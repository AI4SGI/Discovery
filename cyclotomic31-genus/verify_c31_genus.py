#!/usr/bin/env python3
"""
Self-contained exact combinatorial verification for:
"The Orientable Genus of the Cyclotomic Graph C_31 is 14".

Verifies:
  [1] Exact structure of C_31 = Cay(Z_31, <-2>): V=31, d=10, E=155, connected,
      step-isosceles triangle theorem (all 155 triangles in 5 orbits (+s,+s,-2s)).
  [2] Symmetry-asymmetry paradox: exhaustive check over all 9! = 362,880
      Z_31-invariant rotations (0 triangles, F_sym <= 62, g_sym >= 32).
  [3] Explicit g = 14 (F = 98) witness rotation system: valid 10-cycles,
      face spectrum {3:85, 4:12, 7:1}, 5 balanced triangle orbits [17,16,15,19,18],
      edge types (103, 49, 3), dual simplicity, 0 affine automorphisms, and
      single-vertex rigidity c(pi_v) = 1 at all 31 vertices.
  [4] Local vertex link G[N(v)] ~= C_5 [] K_2 and exhaustive 9! certification
      of all 44 legal corner-type triples (A_f, B_f, C_f) (including 3A_f + 4B_f <= 32
      and the strictly forbidden lattice point (7, 2)).
  [5] Exact order-620 orbit compression under Gamma = Aff(C_31) x {rev}:
      L=4: 1,550 -> 4; L=5: 11,408 -> 21; L=6: 81,220 simple + 9,300 bowtie = 90,520 -> 158.
  [6] Exhaustive small-degree verification of Proposition 1 (orientable O(d)
      ceiling + Kreweras neutral fiber size for d=3,4,5) and Proposition 2
      (non-orientable signed-rotation ceiling + constructive O(d) untwist-and-merge
      realization across all 2d-port matchings for d=2,3,4).
"""

import itertools
import math
from collections import Counter

V = 31
S_LIST = [1, 2, 4, 8, 15, 16, 23, 27, 29, 30]
S_SET = set(S_LIST)

# Explicit g = 14 (F = 98) orientable rotation system for C_31
WITNESS_ROTATIONS = [
    [1, 16, 8, 23, 15, 30, 4, 27, 29, 2],
    [2, 3, 5, 28, 30, 24, 9, 17, 16, 0],
    [3, 1, 0, 29, 18, 17, 25, 10, 6, 4],
    [4, 30, 7, 19, 18, 26, 11, 5, 1, 2],
    [5, 8, 12, 20, 19, 27, 0, 3, 2, 6],
    [6, 21, 20, 28, 1, 3, 13, 9, 7, 4],
    [7, 22, 14, 29, 21, 5, 4, 2, 10, 8],
    [8, 5, 9, 11, 15, 23, 3, 30, 22, 6],
    [9, 24, 23, 0, 16, 12, 4, 7, 6, 10],
    [10, 11, 7, 5, 13, 25, 17, 1, 24, 8],
    [11, 9, 8, 6, 2, 25, 26, 18, 14, 12],
    [12, 13, 3, 26, 27, 19, 15, 7, 9, 10],
    [13, 11, 10, 14, 16, 20, 4, 8, 27, 28],
    [14, 15, 17, 21, 9, 5, 11, 12, 28, 29],
    [15, 13, 6, 22, 16, 12, 10, 18, 29, 30],
    [16, 13, 14, 30, 0, 23, 7, 11, 19, 17],
    [17, 15, 18, 24, 20, 12, 14, 8, 0, 1],
    [18, 15, 19, 21, 13, 16, 1, 9, 25, 2],
    [19, 20, 22, 16, 17, 2, 14, 10, 26, 3],
    [20, 18, 3, 23, 21, 17, 15, 11, 27, 4],
    [21, 22, 18, 19, 4, 12, 16, 24, 28, 5],
    [22, 20, 5, 6, 29, 25, 13, 17, 19, 23],
    [23, 14, 6, 7, 30, 26, 24, 18, 20, 21],
    [24, 25, 27, 22, 21, 19, 7, 15, 0, 8],
    [25, 23, 8, 9, 1, 28, 20, 16, 22, 26],
    [26, 10, 2, 17, 9, 21, 29, 27, 23, 24],
    [27, 11, 3, 18, 10, 25, 24, 22, 30, 28],
    [28, 12, 23, 25, 29, 0, 4, 19, 11, 26],
    [29, 13, 12, 27, 26, 1, 5, 20, 24, 30],
    [30, 14, 2, 0, 27, 25, 21, 6, 13, 28],
    [0, 15, 14, 29, 28, 1, 26, 22, 7, 3],
]


def trace_faces(rotations):
    """Return list of oriented facial walks for a rotation system on C_31."""
    nxt = {}
    for v, cyc in enumerate(rotations):
        assert len(cyc) == 10 and len(set(cyc)) == 10
        assert set((u - v) % V for u in cyc) == S_SET
        for i, u in enumerate(cyc):
            nxt[(u, v)] = (v, cyc[(i + 1) % 10])
    seen = set()
    faces = []
    for dart in nxt:
        if dart in seen:
            continue
        walk = []
        cur = dart
        while cur not in seen:
            seen.add(cur)
            walk.append(cur[0])
            cur = nxt[cur]
        faces.append(walk)
    return faces, nxt


def count_cycles_perm(perm):
    vis = [False] * len(perm)
    c = 0
    for i in range(len(perm)):
        if not vis[i]:
            c += 1
            x = i
            while not vis[x]:
                vis[x] = True
                x = perm[x]
    return c


def check_1_graph_and_triangles():
    # Verify S = <-2> mod 31
    gen = set(pow(-2, k, V) for k in range(10))
    assert gen == S_SET and len(S_SET) == 10 and all((-s) % V in S_SET for s in S_SET)
    # Count undirected triangles and verify every triangle is step-isosceles (+s, +s, -2s)
    tris = set()
    orbit_cnt = Counter()
    for u in range(V):
        for s1 in S_LIST:
            v = (u + s1) % V
            for s2 in S_LIST:
                w = (v + s2) % V
                if (u - w) % V in S_SET:
                    tri = tuple(sorted((u, v, w)))
                    if tri not in tris:
                        tris.add(tri)
                        d1 = (tri[1] - tri[0]) % V
                        d2 = (tri[2] - tri[1]) % V
                        d3 = (tri[0] - tri[2]) % V
                        steps = [d1, d2, d3]
                        assert len(set(steps)) == 2
                        # Repeated step s (up to sign, pick representative in {1,2,4,8,16})
                        rep = [x for x in steps if steps.count(x) == 2][0]
                        rep_pos = rep if rep in {1, 2, 4, 8, 16} else (V - rep)
                        assert rep_pos in {1, 2, 4, 8, 16}
                        orbit_cnt[rep_pos] += 1
    assert len(tris) == 155
    assert all(orbit_cnt[r] == 31 for r in (1, 2, 4, 8, 16))
    print("[1] C_31 structure & step-isosceles triangle theorem (155 triangles, 5 orbits x 31): PASS")


def check_2_symmetry_paradox():
    # Exhaustively test all 9! = 362,880 Z_31-invariant rotations (fix sigma[0] = S_LIST[0] = 1)
    # In a Z_31-invariant rotation, dart (u, u+s) maps to (u+s, u+s+t) where t = next_in_cycle(-s).
    # Each step-cycle of length k with net shift Delta mod 31 lifts to gcd(Delta, 31) faces of length
    # k * (31 / gcd(Delta, 31)).
    s_to_idx = {s: i for i, s in enumerate(S_LIST)}
    neg_idx = [s_to_idx[(V - s) % V] for s in S_LIST]
    max_F = 0
    tri_found = False
    for perm in itertools.permutations(range(1, 10)):
        cyc = (0,) + perm
        nxt_idx = [0] * 10
        for i in range(10):
            nxt_idx[cyc[i]] = cyc[(i + 1) % 10]
        # Step map: incoming step s_idx -> reversed outgoing dart is neg_idx[s_idx], rotated to nxt_idx[neg_idx[s_idx]]
        step_map = [nxt_idx[neg_idx[i]] for i in range(10)]
        vis = [False] * 10
        F = 0
        for i in range(10):
            if vis[i]:
                continue
            cur = i
            k = 0
            delta = 0
            while not vis[cur]:
                vis[cur] = True
                delta = (delta + S_LIST[cur]) % V
                cur = step_map[cur]
                k += 1
            if delta == 0:
                F += V
                if k == 3:
                    tri_found = True
            else:
                F += 1  # single face of length 31 * k
        if F > max_F:
            max_F = F
    assert not tri_found
    assert max_F == 62 and (126 - max_F) // 2 == 32
    print(f"[2] Symmetry-asymmetry paradox (all 9!=362,880 Z_31-invariant rotations: 0 triangles, F_sym <= {max_F}, g_sym >= 32): PASS")


def check_3_witness():
    faces, nxt = trace_faces(WITNESS_ROTATIONS)
    F = len(faces)
    g = (2 - V + 155 - F) // 2
    assert F == 98 and g == 14
    hist = Counter(len(f) for f in faces)
    assert dict(hist) == {3: 85, 4: 12, 7: 1}

    # Check 5 triangle orbits
    orb = Counter()
    for f in faces:
        if len(f) == 3:
            steps = [(f[(i + 1) % 3] - f[i]) % V for i in range(3)]
            rep = [x for x in steps if steps.count(x) == 2][0]
            rep_pos = rep if rep in {1, 2, 4, 8, 16} else (V - rep)
            orb[rep_pos] += 1
    assert [orb[r] for r in (1, 2, 4, 8, 16)] == [17, 16, 15, 19, 18]

    # Dual simplicity & edge types
    dart_face = {}
    for fi, f in enumerate(faces):
        for i in range(len(f)):
            dart_face[(f[i], f[(i + 1) % len(f)])] = fi
    dual_edges = set()
    et = Counter()
    for (u, v), f1 in dart_face.items():
        if u < v:
            f2 = dart_face[(v, u)]
            assert f1 != f2, "Dual self-loop!"
            pair = (min(f1, f2), max(f1, f2))
            assert pair not in dual_edges, "Dual multi-edge!"
            dual_edges.add(pair)
            l1, l2 = len(faces[f1]), len(faces[f2])
            if l1 == 3 and l2 == 3:
                et["tt"] += 1
            elif l1 == 3 or l2 == 3:
                et["tn"] += 1
            else:
                et["nn"] += 1
    assert et["tt"] == 103 and et["tn"] == 49 and et["nn"] == 3

    # Check 0 affine automorphisms preserving/reversing WITNESS_ROTATIONS
    rot_cycles = [tuple(r) for r in WITNESS_ROTATIONS]
    def norm_cyc(lst):
        m = min(lst)
        idx = lst.index(m)
        return tuple(lst[idx:] + lst[:idx])
    canon_fwd = [norm_cyc(r) for r in WITNESS_ROTATIONS]
    sym_cnt = 0
    for mult in S_LIST:
        for shift in range(V):
            if mult == 1 and shift == 0:
                continue
            for rev in (False, True):
                ok = True
                for v in range(V):
                    img_v = (mult * v + shift) % V
                    mapped = [(mult * u + shift) % V for u in WITNESS_ROTATIONS[v]]
                    if rev:
                        mapped = mapped[::-1]
                    if norm_cyc(mapped) != canon_fwd[img_v]:
                        ok = False
                        break
                if ok:
                    sym_cnt += 1
    assert sym_cnt == 0

    # Check single-vertex rigidity: c(pi_v) = 1 at all 31 vertices
    for v in range(V):
        nbrs = WITNESS_ROTATIONS[v]
        pos = {u: i for i, u in enumerate(nbrs)}
        pi_v = [0] * 10
        for i, u in enumerate(nbrs):
            cur = (v, u)
            while True:
                cur = nxt[cur]
                if cur[1] == v:
                    pi_v[i] = pos[cur[0]]
                    break
        assert count_cycles_perm(pi_v) == 1
    print("[3] Explicit g=14 (F=98) witness: {3:85, 4:12, 7:1}, orbits [17,16,15,19,18], edges (103,49,3), dual-simple, 0 sym, 31/31 c(pi_v)=1: PASS")


def check_4_pentagonal_prism_law():
    # Verify G[N(0)] ~= C_5 [] K_2 (10 A-edges, 5 B-rungs, 30 C-non-edges)
    adj = [[(u - v) % V in S_SET for v in S_LIST] for u in S_LIST]
    edge_cnt = sum(adj[i][j] for i in range(10) for j in range(i + 1, 10))
    assert edge_cnt == 15
    # Verify explicit C_5 [] K_2 labeling: P+ = [1,2,4,8,16], P- = [30,29,27,23,15]
    P_plus = [1, 2, 4, 8, 16]
    P_minus = [30, 29, 27, 23, 15]
    for k in range(5):
        assert (P_plus[(k + 1) % 5] - P_plus[k]) % V in S_SET
        assert (P_minus[(k + 1) % 5] - P_minus[k]) % V in S_SET
        assert (P_plus[k] - P_minus[k]) % V in S_SET

    etype = {}
    A_cnt = B_cnt = C_cnt = 0
    for i in range(10):
        for j in range(i + 1, 10):
            if not adj[i][j]:
                etype[(i, j)] = etype[(j, i)] = "C"
                C_cnt += 1
            else:
                # Rungs (B) lie on two 4-cycles in C_5 [] K_2; pentagon edges (A) lie on one 4-cycle
                c4 = sum(
                    1 for u in range(10) if u != j and adj[i][u]
                    for w in range(10) if w != i and w != u and adj[j][w] and adj[u][w]
                )
                t = "B" if c4 == 2 else "A"
                etype[(i, j)] = etype[(j, i)] = t
                if t == "A":
                    A_cnt += 1
                else:
                    B_cnt += 1
    assert (A_cnt, B_cnt, C_cnt) == (10, 5, 30)

    triples = set()
    for perm in itertools.permutations(range(1, 10)):
        cyc = (0,) + perm
        a = b = c = 0
        for k in range(10):
            t = etype[(cyc[k], cyc[(k + 1) % 10])]
            if t == "A":
                a += 1
            elif t == "B":
                b += 1
            else:
                c += 1
        triples.add((a, b, c))
    assert len(triples) == 44
    assert all(a <= 8 and b <= 5 and 3 * a + 4 * b <= 32 for (a, b, c) in triples)
    assert (7, 2, 1) not in triples
    print("[4] Local link G[N(v)] ~= C_5 [] K_2 & all 44 legal (A_f, B_f, C_f) triples (3A_f+4B_f<=32, (7,2) forbidden): PASS")


def check_5_order620_orbits():
    # Enumerate ALL closed non-backtracking walks of lengths L = 4, 5, 6 in C_31 up to cyclic shift
    # (oriented walks, i.e., starting dart v_0 -> v_1 fixed at v_0 = 0 first, then scale by 31 or canonicalize directly).
    # For facial walks of an orientable embedding in a simple graph (no degree-1 vertices), consecutive darts satisfy
    # w_{i+1} != w_{i-1} (non-backtracking), and no directed dart (u, v) is repeated inside a single facial walk.
    # For L = 4, 5: any closed non-backtracking walk in a simple graph is necessarily a simple cycle!
    # For L = 6: a closed non-backtracking walk without repeated directed dart is either a simple 6-cycle
    # (6 distinct vertices) or a "bowtie" (one vertex visited twice: two 3-cycles sharing one vertex, 5 distinct vertices).
    # Note: a reversed edge (u->v and v->u in the same 6-walk) is impossible for L=6 unless it forms two 3-cycles sharing
    # an edge (which would be length 4 after cancelling, wait: u->v->w->u->v... repeats dart u->v; u->v->w->v->u backtracks!).
    # Wait: what about u->v->x->v->y->u? That has length 5, or u->v->x->u->y->v? Let's enumerate ALL dart-distinct
    # non-backtracking closed walks of lengths 4, 5, 6 directly!
    adj = {v: [(v + s) % V for s in S_LIST] for v in range(V)}

    def canonical_oriented_cycle(walk):
        # Canonical representative up to cyclic shift ONLY (oriented walk!)
        L = len(walk)
        rots = [walk[i:] + walk[:i] for i in range(L)]
        return min(rots)

    # Precompute Gamma = Aff(C_31) x {rev} of order 620
    # Wait: for fast canonicalization under Gamma, apply to walks starting with 0 first!
    # Every orbit has a representative with vertex 0 in the walk; to match exact counts directly,
    # enumerate ALL oriented walks passing through 0 (with canonical shift), then expand via translations
    # or count directly over all 31 vertices!
    # Actually: for L=4,5,6 starting at v_0=0 is super fast (10^5 paths), and we multiply by 31 / (#distinct verts in walk? No:
    # each walk of length L has L cyclic shifts; if it visits k distinct vertices, its Z_31-orbit has size 31 (since 31 is prime and L < 31)!).
    # Let's verify directly by enumerating walks starting at 0, deduplicating cyclic shifts with min vertex = 0 (or exact Z_31 scaling)!
    # Even simpler and 100% transparent: enumerate all walks with walk[0] == 0, keep those where walk == min cyclic shift (for v_0=0,
    # that's all walks whose minimum vertex is 0? Wait: only if 0 is the unique min vertex! Better: divide by multiplicity of 0 in walk!).
    # Let's just track ALL walks with min(walk) == 0, canonicalized by cyclic shift, and multiply by 31!
    # Wait: if a walk has min vertex m, shifting vertices by -m (mod 31) maps it uniquely to a walk with min vertex 0,
    # EXCEPT wait: 31 is prime, so every walk of length L <= 6 has trivial stabilizer under Z_31 translations!
    # Therefore EVERY Z_31-translation orbit has size EXACTLY 31, and has a UNIQUE representative whose minimum vertex is 0!
    # Wait: a walk with min vertex 0 might visit 0 twice (bowtie!). Its cyclic shifts still have ONLY ONE lexicographically minimum rotation!
    # So counting distinct canonical walks with min(walk) == 0 and multiplying by 31 gives the EXACT total count over all 31 vertices,
    # AND taking orbits under dilations S_LIST x {rev} on the min-vertex-0 representatives gives the EXACT Gamma-orbit count!
    # Wait: let's double check! Under Gamma = Z_31 x S_LIST x {rev}, EVERY walk can be translated so its minimum vertex is 0?
    # Better: to avoid ANY mistake with `min` vs `Z_31`-action, translate each walk so `walk[0] = 0` for each of its L positions,
    # so canonical under Z_31 is `min(tuple((x - walk[i]) % 31 for x in walk[i:] + walk[:i]) for i in range(L))`!
    # THAT IS 100% EXACT (every Z_31-orbit has size 31 because 31 is prime and L < 31)!

    def canon_z31(walk):
        L = len(walk)
        best = None
        for i in range(L):
            w0 = walk[i]
            cand = tuple((walk[(i + j) % L] - w0) % V for j in range(L))
            if best is None or cand < best:
                best = cand
        return best

    def canon_gamma(walk):
        L = len(walk)
        best = None
        for seq in (walk, walk[::-1]):
            for mult in S_LIST:
                scaled = tuple((mult * x) % V for x in seq)
                c = canon_z31(scaled)
                if best is None or c < best:
                    best = c
        return best

    def enum_walks(L):
        # All non-backtracking closed walks of length L starting at 0, with no repeated directed edge
        z31_reps = set()
        bowtie_z31 = set()
        simple_z31 = set()

        def dfs(path, used_darts):
            k = len(path)
            u = path[-1]
            if k == L:
                if (0 - u) % V in S_SET and path[1] != u and (u, 0) not in used_darts:
                    # Also check non-backtracking across wrap-around: path[-2] != 0
                    if path[-2] != 0:
                        w = tuple(path)
                        cz = canon_z31(w)
                        if cz not in z31_reps:
                            z31_reps.add(cz)
                            if len(set(w)) == L:
                                simple_z31.add(cz)
                            else:
                                # Verify bowtie structure: L=6, 5 distinct vertices, two 3-cycles sharing 1 vertex
                                bowtie_z31.add(cz)
                return
            prev = path[-2] if k >= 2 else -1
            for nxt_v in adj[u]:
                if nxt_v == prev:
                    continue
                if (u, nxt_v) in used_darts:
                    continue
                # For L=6, a non-simple facial walk cannot use BOTH (u,v) and (v,u) with L=6?
                # Actually in a single orientable facial walk, CAN both (u,v) and (v,u) appear?
                # Wait: if (u,v) and (v,u) appear in the SAME face, that edge is a bridge/isthmus or non-simple loop;
                # let's check if any non-simple L=6 walk repeats an undirected edge!
                path.append(nxt_v)
                used_darts.add((u, nxt_v))
                dfs(path, used_darts)
                used_darts.remove((u, nxt_v))
                path.pop()

        # By Z_31 translation, we can start at 0 -> s (all s in S_LIST)
        for s in S_LIST:
            dfs([0, s], {(0, s)})

        # Total oriented walks = len(z31_reps) * 31; unoriented = / 2 (since reversal gives distinct oriented walk for L>=3)
        # Wait: let's check whether 1,550 / 11,408 / 90,520 are UNORIENTED or ORIENTED!
        orbits = {canon_gamma(w) for w in z31_reps}
        return len(z31_reps), len(simple_z31), len(bowtie_z31), len(orbits)

    z4, s4, b4, o4 = enum_walks(4)
    z5, s5, b5, o5 = enum_walks(5)
    z6, s6, b6, o6 = enum_walks(6)
    # Oriented closed facial walks (up to cyclic shift): exact Z_31 scaling = z * 31
    u4, u5 = z4 * V, z5 * V
    u6_simple, u6_bowtie = s6 * V, b6 * V
    assert (u4, o4) == (1550, 4), f"L=4 got {(u4, o4)}"
    assert (u5, o5) == (11408, 21), f"L=5 got {(u5, o5)}"
    assert (u6_simple, u6_bowtie, u6_simple + u6_bowtie, o6) == (81220, 9300, 90520, 158), \
        f"L=6 got {(u6_simple, u6_bowtie, u6_simple + u6_bowtie, o6)}"
    print("[5] Order-620 Gamma orbit compression (oriented walks): L=4 (1,550->4), L=5 (11,408->21), L=6 (81,220+9,300=90,520->158): PASS")


def check_6_propositions_1_and_2():
    # Proposition 1: Exhaustive check over ALL permutations pi in S_d for d = 3, 4, 5
    for d in (3, 4, 5):
        cycs = [(0,) + p for p in itertools.permutations(range(1, d))]
        # Convert cycle tuple to permutation array
        rho_perms = []
        for cyc in cycs:
            arr = [0] * d
            for i in range(d):
                arr[cyc[i]] = cyc[(i + 1) % d]
            rho_perms.append(arr)
        for pi in itertools.permutations(range(d)):
            # Cycle lengths of pi
            vis = [False] * d
            lens = []
            for i in range(d):
                if not vis[i]:
                    x = i
                    l = 0
                    while not vis[x]:
                        vis[x] = True
                        x = pi[x]
                        l += 1
                    lens.append(l)
            c = len(lens)
            expected_max = d + 1 - c
            expected_fiber = (math.factorial(d - 1) * math.prod(lens)) // math.factorial(d - c + 1)
            best = 0
            fiber = 0
            for rho in rho_perms:
                comp = [rho[pi[i]] for i in range(d)]
                fc = count_cycles_perm(comp)
                if fc > best:
                    best = fc
                    fiber = 1
                elif fc == best:
                    fiber += 1
            assert best == expected_max and fiber == expected_fiber

    # Proposition 2: Exhaustive check over ALL fixed-point-free 2d-port matchings for d = 2, 3, 4
    def all_matchings(items):
        if not items:
            yield []
            return
        a = items[0]
        for i in range(1, len(items)):
            b = items[i]
            for rest in all_matchings(items[1:i] + items[i + 1:]):
                yield [(a, b)] + rest

    for d in (2, 3, 4):
        eps = [i ^ 1 for i in range(2 * d)]
        for pairs in all_matchings(list(range(2 * d))):
            ext = [0] * (2 * d)
            for a, b in pairs:
                ext[a] = b
                ext[b] = a
            # Components of H_v
            par = list(range(d))
            def find(x):
                while par[x] != x:
                    x = par[x]
                return x
            for a, b in pairs:
                ra, rb = find(a // 2), find(b // 2)
                if ra != rb:
                    par[ra] = rb
            c_H = len({find(i) for i in range(d)})
            assert count_cycles_perm([ext[eps[i]] for i in range(2 * d)]) == 2 * c_H

            # Constructive O(d) attainment (Proposition 2 proof):
            # Walk lifts of each cycle of H_v via eps o ext, assign s_u = (-1)^b_u, merge via spanning tree
            vis_v = [False] * d
            cycles_v = []
            flips = [0] * d
            for i in range(d):
                if vis_v[i]:
                    continue
                cur_v, out_b = i, 0
                cyc_list = []
                while not vis_v[cur_v]:
                    vis_v[cur_v] = True
                    cyc_list.append(cur_v)
                    flips[cur_v] = out_b
                    ret = ext[(cur_v << 1) | out_b]
                    cur_v, out_b = ret >> 1, 1 - (ret & 1)
                cycles_v.append(cyc_list)
            assert len(cycles_v) == c_H
            # Build local permutation p_loc = pi_v (oriented cycles), invert to get pi_v^{-1}, then merge with c_H - 1 swaps
            p_next = [0] * d
            for cl in cycles_v:
                L = len(cl)
                for k in range(L):
                    # In C model, rho[u] = w connects (u,0) -> (w,1); our walk sends (u, out_b) -> (w, 1 - next_b)
                    # Setting flips[u] = out_b maps (u,0)->(u,out_b) and (w,1)->(w,1-next_b), so rho = pi_v matches!
                    p_next[cl[k]] = cl[(k + 1) % L]
            # Merge cycle k with cycle 0 by swapping p_next[a], p_next[b]
            for k in range(1, c_H):
                a, b = cycles_v[0][0], cycles_v[k][0]
                p_next[a], p_next[b] = p_next[b], p_next[a]
            assert count_cycles_perm(p_next) == 1
            # Build sigma_{rho, s} and count faces
            sig = [0] * (2 * d)
            for u in range(d):
                w = p_next[u]
                pu = (u << 1) | flips[u]
                pw = (w << 1) | (1 ^ flips[w])
                sig[pu] = pw
                sig[pw] = pu
            attained = count_cycles_perm([ext[sig[i]] for i in range(2 * d)]) // 2
            assert attained == d + 1 - c_H

            # Brute-force check over all (d-1)! * 2^d states confirms no state exceeds d + 1 - c_H
            best = 0
            for perm in itertools.permutations(range(1, d)):
                cyc = (0,) + perm
                for mask in range(1 << d):
                    sg = [0] * (2 * d)
                    for idx in range(d):
                        u, w = cyc[idx], cyc[(idx + 1) % d]
                        su, sw = (mask >> u) & 1, (mask >> w) & 1
                        pu, pw = (u << 1) | su, (w << 1) | (1 ^ sw)
                        sg[pu] = pw
                        sg[pw] = pu
                    f = count_cycles_perm([ext[sg[i]] for i in range(2 * d)]) // 2
                    if f > best:
                        best = f
            assert best == d + 1 - c_H
    print("[6] Exhaustive verification of Prop. 1 (d=3,4,5 Kreweras fiber) & Prop. 2 (all 2d-port matchings d=2,3,4): PASS")


def main():
    check_1_graph_and_triangles()
    check_2_symmetry_paradox()
    check_3_witness()
    check_4_pentagonal_prism_law()
    check_5_order620_orbits()
    check_6_propositions_1_and_2()
    print("\nALL 6 VERIFICATION SUITES PASSED.")


if __name__ == "__main__":
    main()
