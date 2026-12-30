#!/usr/bin/env python3
"""
Independent End-to-End Formal Auditor for the Complete Proof of g(C_31) = 14.

Checks:
  1. Graph automorphism & orbit completeness (Stab(0) x {rev}, |n_0=0|=1 orbit, |n_0=1|=14 orbits).
  2. Positive control against the verified g=14 (F=98) rotation system (SAT).
  3. Complete tautological logical coverage of ALL 168 base cases (Lemma 0 + Theorems 1..4),
     verifying that every base case is either directly VERIFIED or exhaustively covered by
     a verified tautological sub-split (v3 in {none, v2+1..30} or d1 in {0..9}).
  4. Optional full DRAT re-verification (--recheck-drat): regenerates every CNF from scratch,
     checks SHA-256 against manifest, decompresses each .drat.gz, and runs drat-trim -> s VERIFIED.
"""
import argparse
import gzip
import hashlib
import json
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import c31_g14_encoder as enc


def check_coverage(verified_set: set):
    """Verify every single one of the 168 base cases is either directly in verified_set or exhaustively sub-split."""
    base_cases = enc.list_base_cases()
    covered = []
    missing = []

    def is_covered(cid: str):
        if cid in verified_set:
            return [cid]
        # Check tautological _d1_0..9 split (valid whenever target vertex has n_w >= 1!)
        kind, kw = enc.parse_case_id(cid)
        if kind == "TQ" and kw.get("d1_idx") is None:
            d1_children = [f"{cid}_d1_{k}" for k in range(10)]
            d1_ok = True
            d1_leaves = []
            for ch in d1_children:
                sub = is_covered(ch)
                if sub is None:
                    d1_ok = False
                    break
                d1_leaves.extend(sub)
            if d1_ok:
                if kw["mode"] == "n0_1":
                    return d1_leaves  # n_v >= 1 for ALL v in 0..30!
                v2 = kw.get("v2")
                v3 = kw.get("v3")
                if v2 is None or v2 >= 2 or (v2 == 1 and v3 == "none") or (v2 == 1 and isinstance(v3, int) and v3 >= 3):
                    return d1_leaves
                else:
                    raise AssertionError(f"Unsafe d1 split on {cid}!")

        # Check tautological _v3_ split on a _d1_ leaf: *_v2_XX_d1_Z -> *_v2_XX_v3_none_d1_Z, *_v2_XX_v3_{v2+1..30}_d1_Z
        if kind == "TQ" and kw.get("mode") == "n0_0" and isinstance(kw.get("v2"), int) and kw.get("v3") is None and kw.get("d1_idx") is not None:
            v2 = kw["v2"]
            d1 = kw["d1_idx"]
            base_no_d1 = cid[: -len(f"_d1_{d1}")]
            v3_children = [f"{base_no_d1}_v3_none_d1_{d1}"] + [f"{base_no_d1}_v3_{v3:02d}_d1_{d1}" for v3 in range(v2 + 1, 31)]
            leaves = []
            ok = True
            for ch in v3_children:
                sub = is_covered(ch)
                if sub is None:
                    ok = False
                    break
                leaves.extend(sub)
            if ok:
                return leaves

        # Check tautological _h2_0..9 split (valid for any *_n0_v2_XX with 1 <= v2 <= 30 and h2 is None and v3 is None)
        if kind == "TQ" and kw.get("mode") == "n0_0" and isinstance(kw.get("v2"), int) and kw.get("h2") is None and kw.get("v3") is None and kw.get("d1_idx") is None:
            h2_children = [f"{cid}_h2_{h}" for h in range(10)]
            leaves = []
            ok = True
            for ch in h2_children:
                sub = is_covered(ch)
                if sub is None:
                    ok = False
                    break
                leaves.extend(sub)
            if ok:
                return leaves

        # Check tautological _v3_ split (valid for any *_n0_v2_XX[_h2_Y] with 1 <= v2 <= 30 and v3 is None)
        if kind in ("T1", "TQ") and kw.get("mode") == "n0_0" and isinstance(kw.get("v2"), int) and kw.get("v3") is None and kw.get("d1_idx") is None:
            v2 = kw["v2"]
            v3_children = [f"{cid}_v3_none"] + [f"{cid}_v3_{v3:02d}" for v3 in range(v2 + 1, 31)]
            leaves = []
            ok = True
            for ch in v3_children:
                sub = is_covered(ch)
                if sub is None:
                    ok = False
                    break
                leaves.extend(sub)
            if ok:
                return leaves
        return None

    used_leaves = []
    for bc in base_cases:
        leaves = is_covered(bc)
        if leaves is None:
            missing.append(bc)
        else:
            covered.append((bc, len(leaves)))
            used_leaves.extend(leaves)
    return base_cases, covered, missing, sorted(set(used_leaves))


def recheck_one(cid, manifest_entry, drat_dir: Path, drat_trim: Path):
    drat_gz = drat_dir / f"{cid}.drat.gz"
    if not drat_gz.exists():
        return cid, "MISSING_DRAT_GZ", 0.0
    with tempfile.TemporaryDirectory() as td:
        cnf_p = Path(td) / f"{cid}.cnf"
        drat_p = Path(td) / f"{cid}.drat"
        p0 = subprocess.run([sys.executable, str(Path(__file__).resolve().parent / "c31_g14_encoder.py"),
                             "--case", cid, "--out", str(cnf_p)], capture_output=True, text=True, check=True)
        meta = json.loads(p0.stdout.strip())
        if manifest_entry and manifest_entry.get("cnf_sha256") and meta["cnf_sha256"] != manifest_entry["cnf_sha256"]:
            return cid, "CNF_SHA_MISMATCH", 0.0
        h = hashlib.sha256()
        with gzip.open(drat_gz, "rb") as fin, open(drat_p, "wb") as fout:
            while True:
                b = fin.read(1 << 20)
                if not b:
                    break
                h.update(b)
                fout.write(b)
        if manifest_entry and manifest_entry.get("drat_sha256") and h.hexdigest() != manifest_entry["drat_sha256"]:
            return cid, "DRAT_SHA_MISMATCH", 0.0
        t0 = time.time()
        p2 = subprocess.run([str(drat_trim), str(cnf_p), str(drat_p)], capture_output=True, text=True)
        dt = time.time() - t0
        ok = any(ln.strip() == "s VERIFIED" for ln in p2.stdout.splitlines())
        return cid, ("VERIFIED" if ok else "DRAT_TRIM_FAIL"), dt


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--proof-dir", type=str, required=True)
    ap.add_argument("--g14-txt", type=str, default=None)
    ap.add_argument("--cadical", type=str, default=None)
    ap.add_argument("--drat-trim", type=str, default=None)
    ap.add_argument("--recheck-drat", action="store_true")
    ap.add_argument("--workers", type=int, default=6)
    args = ap.parse_args()

    pdir = Path(args.proof_dir)
    geo = enc.precompute_geometry()
    enc.verify_orbits(geo)
    if args.g14_txt and args.cadical:
        enc.run_sanity_check(geo, args.g14_txt, args.cadical)

    manifest_path = pdir / "final_proof_manifest.json"
    manifest = json.loads(manifest_path.read_text())
    verified_set = {cid for cid, r in manifest.items() if r.get("status") == "VERIFIED"}
    base_cases, covered, missing, used_leaves = check_coverage(verified_set)
    print(f"LOGICAL_COVERAGE: {len(covered)}/{len(base_cases)} base cases covered using {len(used_leaves)} verified DRAT leaves; missing={len(missing)}")
    if missing:
        print("MISSING BASE CASES:", missing)
        sys.exit(1)

    if args.recheck_drat:
        assert args.drat_trim, "--drat-trim required for --recheck-drat"
        drat_dir = pdir / "drat_proofs"
        dt_bin = Path(args.drat_trim)
        t0 = time.time()
        ok = 0
        bad = []
        with ThreadPoolExecutor(max_workers=args.workers) as ex:
            futs = [ex.submit(recheck_one, cid, manifest.get(cid), drat_dir, dt_bin) for cid in used_leaves]
            for f in as_completed(futs):
                cid, st, dt = f.result()
                if st == "VERIFIED":
                    ok += 1
                else:
                    bad.append((cid, st))
                if (ok + len(bad)) % 25 == 0 or (ok + len(bad)) == len(used_leaves):
                    print(f"  rechecked {ok + len(bad)}/{len(used_leaves)}: VERIFIED={ok} BAD={len(bad)} ({time.time()-t0:.1f}s)", flush=True)
        print(f"FULL_DRAT_RECHECK: VERIFIED={ok}/{len(used_leaves)} BAD={bad} wall={time.time()-t0:.1f}s")
        if bad:
            sys.exit(1)


if __name__ == "__main__":
    main()
