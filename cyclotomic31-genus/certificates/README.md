# SAT/DRAT Proof Certificates and Verification Artifacts (Paper 3: g(C<sub>31</sub>) = 14)

The structural lemmas, symmetry–asymmetry paradox, explicit g = 14 (F = 98) witness, local pentagonal prism law, and graph-agnostic O(d) projection theorems of Paper 3 are formally verified in Lean 4 in [`lean/PureMathFormal/Cyclotomic31/`](../lean/Cyclotomic31/) and independently checked in [`scripts/verify_c31_genus.py`](../verify_c31_genus.py).

For the optimality lower bound **Theorem 4** (g(C<sub>31</sub>) ≥ 14, i.e., no orientable cellular embedding of C<sub>31</sub> has F ≥ 100 faces), the full binary DRAT proof files exceed GitHub's single-file and repository size limits (~33 GB uncompressed across two completely independent proofs). To make the computer-assisted optimality proof **directly auditable and reproducible from this repository**, this directory ships:

- **Complete deterministic SAT encoder, logical coverage auditor, and SHA-256 manifest** for the independent direct refutation ([`direct_refutation/`](direct_refutation/)), plus a bundled sample DRAT leaf (`L0_prism_3a4b.drat.gz`, 12.6 KB) so any reviewer can test the end-to-end CNF → SHA-256 → `drat-trim` pipeline immediately offline;
- **Complete sanitized disjoint bundle & tarball manifest** for the primary 9-tier proof chain ([`primary_chain/manifest.json`](primary_chain/manifest.json): 103 disjoint bundles, 1,367 `drat-trim`-verified UNSAT leaves, 21 compressed tarballs).

The bulk `.drat.gz` / `.tar.gz` proof binaries themselves are packaged for external archival hosting (Zenodo / Hugging Face Datasets) with cryptographic checksums matching the manifests shipped here.

---

## 1. Files Included Directly in This Repository

| Path | Description | Verification |
| :--- | :--- | :--- |
| [`direct_refutation/c31_g14_encoder.py`](direct_refutation/c31_g14_encoder.py) | Standalone zero-dependency deterministic CNF encoder for all 5 theorems (`L0`, `T1`–`T4`) covering all 168 base cases (632 leaves) | Regenerates byte-identical CNFs matching `cnf_sha256` |
| [`direct_refutation/verify_complete_proof.py`](direct_refutation/verify_complete_proof.py) | End-to-end auditor checking automorphism orbits (`Stab(0) × {rev}`: 1 + 14), positive control (g = 14 SAT), 168/168 tautological coverage, CNF/DRAT SHA-256 digests, and parallel `drat-trim` re-verification | Run automatically via `verify_c31_certificates.py` |
| [`direct_refutation/final_proof_manifest.json`](direct_refutation/final_proof_manifest.json) | Complete SHA-256 manifest (`vars`, `clauses`, `cnf_sha256`, `drat_bytes`, `drat_sha256`, `drat_gz_bytes`) for all **632** `drat-trim s VERIFIED` leaves | 168/168 base cases covered, 0 missing |
| [`direct_refutation/witness_g14_F98.json`](direct_refutation/witness_g14_F98.json) | Explicit g = 14 (F = 98) orientable rotation system for positive-control SAT testing | Matches Appendix A Table 5 of Paper 3 |
| [`direct_refutation/sample_drats/L0_prism_3a4b.drat.gz`](direct_refutation/sample_drats/L0_prism_3a4b.drat.gz) | Bundled sample UNSAT DRAT proof (Lemma 0: 3A<sub>f</sub> + 4B<sub>f</sub> ≤ 32, 24,987 B raw / 12,615 B `.gz`) for immediate offline `drat-trim` testing | `drat-trim` → `s VERIFIED` (~0.07 s) |
| [`primary_chain/manifest.json`](primary_chain/manifest.json) | Complete disjoint manifest of all **103** bundles, **1,367** DRAT leaves (S1–S9c), and **21** `.tar.gz` proof shards with SHA-256 digests | Disjoint sums match Table 2 of Paper 3 |

---

## 2. Contents of the External Bulk DRAT Archives

| Archive Bundle | Role in Paper 3 | Leaves / Certificates | Uncompressed Size | Compressed Size | Independent Checker |
| :--- | :--- | :---: | :---: | :---: | :--- |
| **Archive A: Disjoint 9-Tier Clean Chain** | Primary refutation of all F ≥ 100 (g ≤ 13), 103 disjoint bundles (S1–S9c) | 1,367 DRAT proofs (1,367 CNFs) | 10.93 GB DRAT + 7.52 GB CNF | 4.25 GB (21 `.tar.gz` shards) | `drat-trim` (`s VERIFIED`) |
| **Archive B: Independent Direct Refutation** | Disjoint encoding & base-case partition (168 base cases), independently establishing g(C<sub>31</sub>) ≥ 14 and t<sub>max</sub>(C<sub>31</sub>) ≤ 92 | 632 DRAT proofs (632 CNFs) | 21.86 GB DRAT | 12.27 GB (632 `.drat.gz` files) | `drat-trim` (`s VERIFIED`) |
| **Archive C: Benchmark Embedding Certificates** | All 470 orientable (24-graph controlled ablation + 20 extended 120 s runs) & signed-rotation Euler-genus embeddings reported in Section 4 / Tables 3–4 | 470 rotation / signed-rotation JSON files | ~18 MB | ~3.2 MB `.tar.gz` | Pure-Python face-trace verifier |

---

## 3. Disjoint Breakdown of Archive A (1,367 DRAT Leaves across 103 Bundles)

| Tier | Regime Refuted | Bundles | DRAT Leaves | Status |
| :--- | :--- | :---: | :---: | :---: |
| **S1** | F ≥ 102 (t ≥ 98, symmetry-free) | 1 | 1 (244.4 MB) | 100% `drat-trim` verified |
| **S2** | F = 100, t = 97 (3 non-triangular faces, ℓ<sub>max</sub> ≤ 11) | 1 | 1 (8.67 MB) | 100% `drat-trim` verified |
| **S3–S7** | F = 100, t ∈ {90, 93, 94, 95, 96} (t=96: 1, t=95: 1, t=94: 33, t=93: 66, t=90: 1) | 7 | 102 | 100% `drat-trim` verified |
| **S8** | F = 100, t = 91 ({4<sup>8</sup>, 5<sup>1</sup>}, 463/463 splits: 58 bundles / 851 DRATs) + shared K ≥ 9 (t ∈ {90,91,92}: 1 bundle / 57 DRATs) | 59 | 908 | 100% `drat-trim` verified |
| **S9a** | F = 100, t = 92: remaining K ∉ {4, 5, 6} & 59/59 non-residual distributions | 16 | 100 | 100% `drat-trim` verified |
| **S9b** | F = 100, t = 92: Pattern A {4<sup>6</sup>, 5<sup>2</sup>} (8 residual dists × 21 pentagon orbits) | 2 | 168 | 100% `drat-trim` verified |
| **S9c** | F = 100, t = 92: Pattern B {4<sup>7</sup>, 6<sup>1</sup>} (8 dists × 158 6-walk orbits, incl. bowties) | 17 | 87 (batch-selected) | 100% `drat-trim` verified |
| **Total** | **All F ≥ 100 (g ≤ 13) — disjoint sum** | **103** | **1,367** | **100% verified, 0 gaps** |

---

## 4. Trusted Computing Base (TCB) & Offline Verification Commands

Following Remark 1 of [`The_Orientable_Genus_of_the_Cyclotomic_Graph_C31_is_14.pdf`](../The_Orientable_Genus_of_the_Cyclotomic_Graph_C31_is_14.pdf), g(C<sub>31</sub>) = 14 separates cleanly into:

1. **Formally Proved in Lean 4** (`lean/PureMathFormal/Cyclotomic31/`, zero `sorry`, zero `native_decide`): Euler parity (F = 126 − 2g), Euler lower bound g ≥ 12, excess identities (t ≥ 4F − 310), symmetry–asymmetry paradox, local pentagonal prism law (G[N(v)] ≅ C<sub>5</sub> □ K<sub>2</sub>, 3A<sub>f</sub> + 4B<sub>f</sub> ≤ 32, t<sub>v</sub> + C<sub>f</sub> ≤ 10, impossibility of (7, 2, 1)), exact verification of the g = 14 (F = 98) witness, and both O(d) projection propositions.
2. **Checked by `drat-trim`**: Every individual CNF leaf in Archive A (1,367 leaves) and Archive B (632 leaves) is certified unsatisfiable independently of the SAT solver (`CaDiCaL` / `Kissat`) by [`drat-trim`](https://github.com/marijnheule/drat-trim).
3. **Audited Encoder & Orbit Partition**:
   - Immediately verifiable offline from this repository:

```bash
# 1. Verify orbits, 168/168 tautological coverage, deterministic CNF SHA-256 across L0..T4,
#    bundled sample DRAT digest, and Archive A 103-bundle / 1,367-leaf disjoint manifest:
python verify_c31_certificates.py

# 2. Optional immediate drat-trim check on the bundled Lemma 0 sample proof (~0.07 s):
python certificates/direct_refutation/c31_g14_encoder.py --case L0_prism_3a4b --out /tmp/L0.cnf
gzip -dc certificates/direct_refutation/sample_drats/L0_prism_3a4b.drat.gz > /tmp/L0.drat
drat-trim /tmp/L0.cnf /tmp/L0.drat   # expects: s VERIFIED

# 3. Full offline re-verification of all 632 Archive B leaves (after placing downloaded
#    drat_proofs/*.drat.gz into certificates/direct_refutation/drat_proofs/):
python certificates/direct_refutation/verify_complete_proof.py \
  --proof-dir certificates/direct_refutation \
  --drat-trim /path/to/drat-trim \
  --recheck-drat --workers 8
```

*(External Zenodo / Hugging Face Datasets DOIs for the bulk Archive A and Archive B `.drat.gz` / `.tar.gz` binaries will be linked here upon external archival publication.)*
