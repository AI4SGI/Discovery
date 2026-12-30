#!/usr/bin/env python3
"""
Zero-dependency verification of the C_31 SAT/DRAT certificate manifests and encoder.

Checks:
  1. Direct Refutation (Archive B, certificates/direct_refutation/):
     - Automorphism orbits: |Stab(0) x {rev}| = 20, n_0 = 0 (1 orbit), n_0 = 1 (14 orbits).
     - Complete tautological coverage: 168/168 base cases covered by 632 verified DRAT leaves.
     - Deterministic CNF regeneration + exact SHA-256 verification across all 5 theorems (L0, T1..T4).
     - Bundled sample DRAT certificate (L0_prism_3a4b.drat.gz) decompressed SHA-256 match.
  2. Primary 9-Tier Chain (Archive A, certificates/primary_chain/manifest.json):
     - Disjoint manifest sum: 103 bundles, 1,367 DRAT leaves across S1..S9c, 21 archive tarballs.
"""

from __future__ import annotations

import gzip
import hashlib
import json
import pathlib
import subprocess
import sys
import tempfile

WORK_DIR = pathlib.Path(__file__).resolve().parent
CERT_DIR = WORK_DIR / "certificates"
DIR_B = CERT_DIR / "direct_refutation"
DIR_A = CERT_DIR / "primary_chain"

sys.path.insert(0, str(DIR_B))
import c31_g14_encoder as enc  # noqa: E402
import verify_complete_proof as vcp  # noqa: E402


def verify_archive_b() -> None:
    geo = enc.precompute_geometry()
    enc.verify_orbits(geo)

    manifest = json.loads((DIR_B / "final_proof_manifest.json").read_text(encoding="utf-8"))
    verified_set = {cid for cid, rec in manifest.items() if rec.get("status") == "VERIFIED"}
    base_cases, covered, missing, used_leaves = vcp.check_coverage(verified_set)
    assert len(base_cases) == 168, f"Expected 168 base cases, got {len(base_cases)}"
    assert len(covered) == 168 and len(missing) == 0, f"Missing base cases: {missing}"
    assert len(used_leaves) == 632, f"Expected 632 leaves, got {len(used_leaves)}"
    print(f"[1] Archive B logical coverage: {len(covered)}/{len(base_cases)} base cases -> {len(used_leaves)} verified leaves: PASS")

    # Deterministic CNF regeneration + exact SHA-256 match across all 5 theorems (L0, T1, T2, T3, T4)
    spot_cases = [
        "L0_prism_3a4b",
        "T1_t93_n0_v2_29",
        "T2_t92_q6_n0_v2_06_h2_4",
        "T3_t91_q8_n0_v2_01_v3_04",
        "T4_t90_q10_n0_v2_none_d1_5",
    ]
    with tempfile.TemporaryDirectory() as td:
        for cid in spot_cases:
            rec = manifest[cid]
            cnf_path = pathlib.Path(td) / f"{cid}.cnf"
            proc = subprocess.run(
                [sys.executable, "-B", str(DIR_B / "c31_g14_encoder.py"), "--case", cid, "--out", str(cnf_path)],
                capture_output=True,
                text=True,
                check=True,
            )
            meta = json.loads(proc.stdout.strip())
            assert meta["cnf_sha256"] == rec["cnf_sha256"], f"CNF SHA mismatch on {cid}"
            assert meta["vars"] == rec["vars"] and meta["clauses"] == rec["clauses"], f"CNF size mismatch on {cid}"
    print(f"[2] Archive B deterministic CNF SHA-256 spot-check (5/5 theorems L0..T4): PASS")

    # Bundled sample DRAT certificate digest check
    sample_gz = DIR_B / "sample_drats" / "L0_prism_3a4b.drat.gz"
    assert sample_gz.is_file(), f"Missing bundled sample DRAT: {sample_gz}"
    h = hashlib.sha256()
    raw_len = 0
    with gzip.open(sample_gz, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
            raw_len += len(chunk)
    rec0 = manifest["L0_prism_3a4b"]
    assert raw_len == rec0["drat_bytes"] and h.hexdigest() == rec0["drat_sha256"]
    print(f"[3] Bundled sample DRAT L0_prism_3a4b.drat.gz ({raw_len:,} B raw) SHA-256 match: PASS")


def verify_archive_a() -> None:
    m = json.loads((DIR_A / "manifest.json").read_text(encoding="utf-8"))
    bundles = m["bundles"]
    assert m["total_bundles"] == len(bundles) == 103
    assert m["total_drat_leaves"] == sum(b["cases_count"] for b in bundles) == 1367
    assert len(m["drat_tarballs"]) == 21
    # Verify exact tier sums matching Table 2 of Paper 3
    groups = [
        ("S1", lambda r: r.startswith("F>=102"), 1, 1),
        ("S2", lambda r: r == "F=100 t=97", 1, 1),
        ("S3-S7", lambda r: r in ("F=100 t=96", "F=100 t=95", "F=100 t=94") or r.startswith("F=100 t=93") or r.startswith("F=100 t=90"), 7, 102),
        ("S8(+K>=9)", lambda r: r.startswith("F=100 K>=9") or r.startswith("F=100 t=91"), 59, 908),
        ("S9a", lambda r: r.startswith("F=100 t=92") and "PatA" not in r and "PatB" not in r, 16, 100),
        ("S9b", lambda r: "PatA" in r, 2, 168),
        ("S9c", lambda r: "PatB" in r, 17, 87),
    ]
    seen = set()
    for name, pred, exp_b, exp_c in groups:
        matched = [b for b in bundles if pred(b["role"])]
        for b in matched:
            assert b["index"] not in seen, f"Bundle {b['index']} double-counted"
            seen.add(b["index"])
        assert len(matched) == exp_b, f"{name}: expected {exp_b} bundles, got {len(matched)}"
        got_c = sum(b["cases_count"] for b in matched)
        assert got_c == exp_c, f"{name}: expected {exp_c} DRATs, got {got_c}"
    assert len(seen) == 103
    print("[4] Archive A disjoint manifest partition (103 bundles, 1,367 DRATs across S1..S9c, 21 tarballs): PASS")


def main() -> int:
    verify_archive_b()
    verify_archive_a()
    print("\nALL 4 C_31 SAT/DRAT CERTIFICATE CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
