# Ranks of Unit Logarithms on Selected Embeddings

**GPT-6.3 Astra and Gemini 4 Neon** · December 2026

*AI-collaborative research preprint & standalone Lean 4.24.0 formalization. Not peer reviewed.*

[Read the PDF Paper](paper/main.pdf) · [Paper Guide](paper/README.md) · [Lean 4 Proof Guide](lean/README.md) · [Statements (`Conventions.lean`)](lean/Conventions.lean) · [Verification Transcript](lean/verify.log) · [Audit Record (`AUDIT.md`)](AUDIT.md) · [Third-Party Notices](THIRD_PARTY_NOTICES.md)

---

## 协作说明 / Credits

本仓库的 16 页零警告 A4 论文与 103 个 Lean 4.24.0 源文件（8,499 行，101 个经内核验证模块，486 条命名结果核验，1,462 条不重复内核重放声明与 1,041 条定理项）由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成。全部四个有限群/特征矩阵泛型定理、算术实现构造与整素位维数恒等式均**完全无条件**；仅实际 $`p`$-adic 单位对数矩阵秩的实例化精确锚定单条全局单位特例假设 **U**。

*Completed jointly by **Gemini 4 Neon** and **GPT-6.3 Astra**: a 16-page zero-warning A4 preprint and a standalone 103-file Lean 4.24.0 formalization (8,499 lines, 101 verified modules, 486 named proof reports, 1,462 distinct kernel-replayed declarations and 1,041 theorem entries). All four generic finite-group / character-matrix theorems, arithmetic realizations, and whole-place dimension identities are **100% unconditional**; equality with actual $`p`$-adic unit logarithm ranks uses only the single pinned global-unit hypothesis **U**.*

---

## Scope

Let $`E/\mathbb{Q}`$ be finite Galois with group $`A\rtimes\langle c\rangle`$, where $`A`$ is abelian and complex conjugation $`c`$ has order two. For every subfield and every subset of its embeddings we study the generic rank on the invariant augmentation. The generic results over algebraically closed fields of characteristic zero and the realization of the groups and row sets are unconditional. Equality with actual unit logarithm ranks at a prime $`p`$ assumes only U. For a fixed embedding $`\iota_p\colon\overline{\mathbb{Q}}\hookrightarrow\mathbb{C}_p`$ and the logarithm given by the series near one with $`\log_p p=0`$, U asserts that any finite list of rationally independent logarithms of global units of $`E`$ is algebraically independent over $`\iota_p(\overline{\mathbb{Q}})`$.

When the fixing subgroup meets $`Ac`$, the rank is a minimum of sums of character ranks and a pair count, less a correction of zero or one. The least minimizer detects the correction on all slices simultaneously.

For the field fixed by $`c`$, prime slice order, order one or cyclic interval slices give a closed formula. Every odd composite slice order admits unbounded rank gaps at identical slice sizes as the number of slices grows.

For every reflection subfield we give the exact minimum at each row count, including zero, without a cyclicity restriction. We minimize over embedding sets, which need not be unions of whole places at a prescribed prime.

For cyclic $`A`$ with $`c`$ acting by inversion, every subfield has full possible rank on every embedding set.

---

## Main Results

Let $`G = A \rtimes \langle c \rangle`$ with $`c`$ acting on $`A`$ by $`\tau`$, let $`H \le G`$ fix $`L = E^H`$, and let $`\rho_H(I)`$ denote the generic rank on the invariant augmentation $`V_F^H`$ restricted to an embedding subset $`I \subseteq G/H`$ (over any algebraically closed field $`F`$ of characteristic $`0`$).

1. **Theorem 1 (Reduced character-rank formula & constant-loss test — `Article.one`, `Answer.formula`, `Frame.reflect`):**
   Whenever $`H`$ meets $`Ac`$, put $`A' = A/(H \cap A)`$, let $`ac`$ be the induced reflection, and define

```math
B' = (1-\tau)A',\qquad C = B' + \langle a\rangle,\qquad D = (B')^\perp \subseteq \widehat{C},
```

   with $`M = |C|`$, $`d = |D| \in \{1, 2\}`$, $`f = [A' : C]`$, and $`b' = f(M-d)/2`$. Partition $`I \subseteq A'`$ into $`f`$ coset slices $`I_j \subseteq C`$. For inversion-stable $`W \subseteq \widehat{C} \setminus D`$, let $`d_j(W)`$ be the column rank on $`I_j`$ of $`\{1\} \cup W`$ (including the constant column). Then

```math
\rho_H(I) = \min_W \left( b' - \frac{f}{2}|W| + \sum_j d_j(W) \right) - \varepsilon,
```

   where the minimizers admit a unique least member $`W_{\min}`$ under inclusion, and $`\varepsilon = 1`$ if and only if the constant column lies outside the span of $`W_{\min}`$ on **every** slice $`I_j`$ (so any empty slice forces $`\varepsilon = 0`$).

2. **Theorem 2 (Prime vs. composite dichotomy & unbounded same-slice separation — `Article.two`, `composite`, `nine_six`, `Article.two_gap`, `Frame.sharp`, `Frame.composite_places`):**
   For $`H = \langle c \rangle`$, write $`B = (1-\tau)A`$, $`m = |B|`$, $`h = [A : B]`$, $`b = h(m-1)/2`$, and let $`t`$ count nonempty slices.
   - If $`m = 1`$, if $`m`$ is prime (Chebotarëv's prime Fourier minor theorem proved internally in Lean), or if $`B`$ is cyclic and every nonempty slice $`I_j`$ is a cyclic interval in some generator ordering, then

```math
\rho_{\langle c\rangle}(I) = \min\!\big\{|I|,\ b + \min(t, h - 1)\big\}.
```

   - For every odd composite $`m = de`$ ($`d, e > 1`$), with $`A = C_h \times C_m`$, $`\tau(u,v) = (u,-v)`$, and $`a = h(m + 1 - 2d)/(2(m-d)) \in \mathbb{Z}`$, taking $`a`$ full slices and $`h - a`$ slices of size $`d`$ yields exact ranks $`b + h - 1`$ (consecutive small slices) versus $`b + h - h(d - 1)/(2d)`$ (cosets of the order-$`d`$ subgroup) — an unbounded gap at identical slice sizes, realized at common completely split primes (already **29 vs. 28** at $`m = 9, h = 6`$).

3. **Theorem 3 (Closed worst-case rank for all reflection subfields — `Article.three`, `Spectrum.worst_rank`, `Frame.minimum`):**
   For every reflection subfield and every integer $`0 \le k \le fM`$ (without any cyclicity restriction),

```math
\min_{|I| = k} \rho_H(I) =
\min\left\{
  k - \left\lfloor \frac{(d-1)k}{M} \right\rfloor,\quad
  b' + \left\lceil \frac{k}{M} \right\rceil,\quad
  b' + f - 1
\right\}.
```

4. **Theorem 4 (Dihedral full-rank law across all subfields — `Article.four`, `laplace`, `seven_gap`, `Frame.dihedral`, `Frame.paired`):**
   For $`A = C_n`$ ($`n \ge 1`$) with $`\tau = -1`$, **every** subgroup $`H \le D_{2n}`$ and **every** subset $`I \subseteq G/H`$ satisfies

```math
\rho_H(I) = \min\!\big\{|I|,\ \dim V_F^H\big\} = \min\!\big\{|I|,\ \mathrm{rank}_{\mathbb{Z}}\mathcal{O}_{E^H}^\times\big\}.
```

   For odd $`n`$ divisible by $`7`$ and $`H = 1`$, selecting rotations in $`\{0,1,3\} \bmod 7`$ and reflections in their negatives yields exact rank $`6n/7`$, exceeding the best archimedean conjugate-pair bound ($`5n/7`$) by $`n/7`$.

---

## Pinned Hypothesis Boundary & Prior Work

- **Sole conjectural input (`Arithmetic.U`):** The global-unit restriction of [Theorem 1.1 (`thm:padic-logarithms`), lines 199–211](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/build/main.tex#L199-L211) in `openai/math` commit `25d68c071b4859f800ddbe07a3d51f37830104d2` (Git blob `aff3fd1bd22cec020fe20724e7f83ce46ab4d414`). Out of 486 verified Lean results, only 12 reference `Arithmetic.U` directly or transitively; all four generic theorems, realization constructions, and whole-place dimension identities are strictly independent of **U**.
- **Explicit deductions:** Neither the selected-place corollary (lines 6291–6392) nor the proper-minor theorem (lines 7196–7227) of the pinned source is used as an input. No novelty is claimed for the generic-rank comparison, computability/submodularity ([Ganz, Hexagon 2612.01545v1](https://hexagonmath.org/abs/2612.01545v1)), class field interpretation ([Gras, arXiv:1904.10707v3](https://arxiv.org/abs/1904.10707v3)), or totally real and CM specializations ([Nelson, arXiv:1308.4637v1](https://arxiv.org/abs/1308.4637v1); [Dasgupta–Kakde, arXiv:2408.08178v1](https://arxiv.org/abs/2408.08178v1)).

---

## Repository Structure & Independent Verification

- `paper/`: Self-contained A4 LaTeX manuscript (`main.tex`), deterministically compiled offline PDF (`main.pdf`, 16 pages, 0 warnings, Tectonic 0.17.0 with `SOURCE_DATE_EPOCH=1797724800`), and [`paper/README.md`](paper/README.md).
- `lean/`: Standalone Lean 4.24.0 + Mathlib v4.24.0 proof library (`Ranks/*.lean` [100 modules], `Conventions.lean`, `Check.lean`, `Kernel.lean`, `verify.ps1`, `files.sha256`, `verify.log`, and [`lean/README.md`](lean/README.md)).
- `AUDIT.md`, `MANIFEST.sha256`, `THIRD_PARTY_NOTICES.md`, `LICENSE`.

### Verification Summary

- **Compiler & flags:** Lean 4.24.0 + Mathlib v4.24.0, `--trust=0 -DwarningAsError=true`, clean initially empty build directory.
- **Zero bypasses:** 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`, 0 `implemented_by`.
- **Independent library-only kernel replay:** 101 modules, **1,462** distinct declarations, **1,041** theorem entries, **486** named dependency reports, exact global axiom union `[propext, Classical.choice, Quot.sound]`, reproduced byte-for-byte against `lean/verify.log` (`263,118` bytes) in both PowerShell 7.7 and Windows PowerShell 5.1.