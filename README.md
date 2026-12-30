<a id="english"></a>

# AI4SGI Discovery

**AI4SGI Team, Shanghai AI Laboratory**

**English** · [中文](#chinese)

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.37.1%20%2B%20Mathlib-blue)](#results)
[![License](https://img.shields.io/badge/License-MIT%20%2F%20CC%20BY%204.0-lightgrey)](LICENSE)

This repository hosts open-problem solutions in pure mathematics developed by the **AI4SGI Team at Shanghai AI Laboratory** using open-weight models paired with our agent system. Each result lives in its own self-contained folder containing the manuscript (PDF), standalone Lean 4 + Mathlib formalization, and independent verification scripts and certificates.

---

## Results

1. **A Counterexample to Simplicity of Prime-Length Cyclic Roots** — [`cyclic13-singular-root/`](cyclic13-singular-root/)
   [PDF](cyclic13-singular-root/A_Counterexample_to_Simplicity_of_Prime-Length_Cyclic_Roots.pdf) · [Lean 4](cyclic13-singular-root/lean/) · [Verify](cyclic13-singular-root/verify_cyclic13.py)
   Constructs an explicit isolated singular cyclic 13-root over a degree-12 palindromic number field with Jacobian corank 2 and local intersection multiplicity 4, answering Haagerup's prime-length simplicity question negatively. The unit-torus Galois conjugates yield six mutually permutation-equivalent non-Butson 13 × 13 circulant complex Hadamard matrices.

2. **The Banica–Nechita Averaged Second-Variation Inequality for Real Symmetric Orthogonal Circulants** — [`circulant-inequality/`](circulant-inequality/)
   [PDF](circulant-inequality/The_Banica-Nechita_Averaged_Second-Variation_Inequality_for_Real_Symmetric_Orthogonal_Circulants.pdf) · [Lean 4](circulant-inequality/lean/) · [Verify](circulant-inequality/verify_circulant_inequality.py)
   Proves the real symmetric case of Banica and Nechita's (2018) Conjecture 7.8 across all orders n ≥ 1 (strictly negative for every odd n ≥ 7, every n ≡ 2 (mod 4), and n ∈ {3, 6}), with a complete classification of equality cases. As an immediate consequence, every non-flat real symmetric orthogonal circulant matrix fails to locally maximize the entrywise ℓ<sup>1</sup>-norm in U(n).

3. **The Orientable Genus of the Cyclotomic Graph C<sub>31</sub> is 14** — [`cyclotomic31-genus/`](cyclotomic31-genus/)
   [PDF](cyclotomic31-genus/The_Orientable_Genus_of_the_Cyclotomic_Graph_C31_is_14.pdf) · [Lean 4](cyclotomic31-genus/lean/) · [Verify](cyclotomic31-genus/verify_c31_genus.py) · [SAT/DRAT Certificates](cyclotomic31-genus/certificates/README.md)
   Determines the exact orientable genus g(C<sub>31</sub>) = 14 (F<sub>max</sub> = 98), closing the open interval [12, 26] via an explicit asymmetric 98-face embedding (overcoming a ℤ<sub>31</sub>-symmetry obstruction at g<sub>sym</sub> ≥ 32) and two independent `drat-trim`-verified UNSAT refutations of all F ≥ 100. The underlying O(d) single-vertex algebraic projection extends to arbitrary graphs and signed Euler-genus embeddings, improving 9/10 selected `PAGE-2026` benchmark upper bounds.

---

## Verification

- **Python checks** (`sympy` and `mpmath` for works 1–2; zero external dependencies for work 3):
  ```bash
  pip install sympy mpmath
  python cyclic13-singular-root/verify_cyclic13.py
  python circulant-inequality/verify_circulant_inequality.py
  python cyclotomic31-genus/verify_c31_genus.py
  python cyclotomic31-genus/verify_c31_certificates.py
  ```
- **Lean 4 + Mathlib build & axiom audit** (each `<work>/lean/` is a standalone Lean 4.37.1 package depending only on `[propext, Classical.choice, Quot.sound]`; for `cyclotomic31-genus`, Lean 4 covers all structural, witness, and projection theorems while the g(C<sub>31</sub>) ≥ 14 lower bound is certified via `drat-trim` in [`cyclotomic31-genus/certificates/`](cyclotomic31-genus/certificates/README.md)):
  ```bash
  cd <work>/lean && lake exe cache get && lake build
  ```

---

## Citation

```bibtex
@misc{ai4sgi2026cyclic13,
  author = {{AI4SGI Team, Shanghai AI Laboratory}},
  title  = {A Counterexample to Simplicity of Prime-Length Cyclic Roots},
  year   = {2026},
  month  = dec,
  url    = {https://github.com/AI4SGI/Discovery}
}

@misc{ai4sgi2026circulant,
  author = {{AI4SGI Team, Shanghai AI Laboratory}},
  title  = {The Banica--Nechita Averaged Second-Variation Inequality for Real Symmetric Orthogonal Circulants},
  year   = {2026},
  month  = dec,
  url    = {https://github.com/AI4SGI/Discovery}
}

@misc{ai4sgi2026cyclotomic31,
  author = {{AI4SGI Team, Shanghai AI Laboratory}},
  title  = {The Orientable Genus of the Cyclotomic Graph $C_{31}$ is $14$},
  year   = {2026},
  month  = dec,
  url    = {https://github.com/AI4SGI/Discovery}
}
```

## License

- Code, verification scripts, Lean 4 formalizations, and certificate tools: [MIT License](LICENSE).
- Manuscripts (PDFs): [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

---
---

<a id="chinese"></a>

# AI4SGI Discovery

**上海人工智能实验室 AI4SGI 团队**

[English](#english) · **中文**

本仓库收录**上海人工智能实验室 AI4SGI 团队**使用开源权重模型配合自研智能体系统完成的纯数学公开问题解答。每项成果各自独立成目录，包含完整论文（PDF）、独立的 Lean 4 + Mathlib 形式化工程以及可复现验证脚本与证书。

---

## 现有成果

1. **素数阶循环根单根性的一个反例** — [`cyclic13-singular-root/`](cyclic13-singular-root/)
   [PDF](cyclic13-singular-root/A_Counterexample_to_Simplicity_of_Prime-Length_Cyclic_Roots.pdf) · [Lean 4](cyclic13-singular-root/lean/) · [验证脚本](cyclic13-singular-root/verify_cyclic13.py)
   在 12 次回文数域上显式构造出一个孤立奇异循环 13-根，其雅可比余秩为 2、局部交重数为 4，否定回答了 Haagerup 的素数阶循环根单根性问题。其单位环面共轭根给出 6 个彼此置换等价的非 Butson 型 13 × 13 循环复 Hadamard 矩阵。

2. **实对称正交循环矩阵上的 Banica–Nechita 平均二阶变分不等式** — [`circulant-inequality/`](circulant-inequality/)
   [PDF](circulant-inequality/The_Banica-Nechita_Averaged_Second-Variation_Inequality_for_Real_Symmetric_Orthogonal_Circulants.pdf) · [Lean 4](circulant-inequality/lean/) · [验证脚本](circulant-inequality/verify_circulant_inequality.py)
   对全部阶数 n ≥ 1 证明了 Banica 与 Nechita (2018) Conjecture 7.8 的实对称情形（对一切奇数 n ≥ 7、一切 n ≡ 2 (mod 4) 及 n ∈ {3, 6} 严格为负），并给出等号情形的完整分类。由此直接推出一切非平坦实对称正交循环矩阵均不是 U(n) 上逐项 ℓ<sup>1</sup>-范数的局部极大值点。

3. **分圆图 C<sub>31</sub> 的可定向亏格为 14** — [`cyclotomic31-genus/`](cyclotomic31-genus/)
   [PDF](cyclotomic31-genus/The_Orientable_Genus_of_the_Cyclotomic_Graph_C31_is_14.pdf) · [Lean 4](cyclotomic31-genus/lean/) · [验证脚本](cyclotomic31-genus/verify_c31_genus.py) · [SAT/DRAT 证书](cyclotomic31-genus/certificates/README.md)
   精确确定分圆图 C<sub>31</sub> 的可定向亏格为 g(C<sub>31</sub>) = 14（F<sub>max</sub> = 98），借助一个非对称 98 面嵌入（突破 g<sub>sym</sub> ≥ 32 的 ℤ<sub>31</sub> 平移对称障碍）与两套独立的 `drat-trim` 校验 UNSAT 反驳（排除全部 F ≥ 100），闭合了开放区间 [12, 26]。背后的 O(d) 单顶点代数投影方法适用于任意图与带符号欧拉亏格，改进了 `PAGE-2026` 10 张未闭合基准图中的 9 张上界。

---

## 快速验证

- **Python 验证脚本**（工作 1–2 需 `sympy` 与 `mpmath`，工作 3 零外部依赖）：
  ```bash
  pip install sympy mpmath
  python cyclic13-singular-root/verify_cyclic13.py
  python circulant-inequality/verify_circulant_inequality.py
  python cyclotomic31-genus/verify_c31_genus.py
  python cyclotomic31-genus/verify_c31_certificates.py
  ```
- **Lean 4 + Mathlib 编译与公理审计**（每个 `<work>/lean/` 均为独立的 Lean 4.37.1 工程，仅依赖 `[propext, Classical.choice, Quot.sound]`；其中 `cyclotomic31-genus` 的结构引理、上界见证与投影定理在 Lean 4 中验证，最优性下界 g(C<sub>31</sub>) ≥ 14 由 [`cyclotomic31-genus/certificates/`](cyclotomic31-genus/certificates/README.md) 中的 `drat-trim` 证书验证）：
  ```bash
  cd <work>/lean && lake exe cache get && lake build
  ```

---

## 引用与许可

- BibTeX 引用见上方 [Citation](#citation)。
- 代码、验证脚本、Lean 4 形式化与证书工具采用 [MIT 许可](LICENSE)；论文（PDF）采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 许可。
