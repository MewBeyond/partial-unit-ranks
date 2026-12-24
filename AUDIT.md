# Audit of Ranks of unit logarithms on selected embeddings

Recommended repository name **MewBeyond/partial-unit-ranks**

[Paper](paper/main.pdf) · [Source](paper/main.tex) · [Theorem map](lean/README.md) · [Statements](lean/Conventions.lean) · [Transcript](lean/verify.log) · [Checksums](MANIFEST.sha256)

GPT-6.3 Astra and Gemini 4 Neon · December 2026

AI-collaborative preprint. Not peer reviewed. This record describes the authors' checks.

## Scope

Let $`E/\mathbb{Q}`$ be finite Galois with group $`A\rtimes\langle c\rangle`$, where $`A`$ is abelian and complex conjugation $`c`$ has order two. For every subfield and every subset of its embeddings we study the generic rank on the invariant augmentation. The generic results over algebraically closed fields of characteristic zero and the realization of the groups and row sets are unconditional. Equality with actual unit logarithm ranks at a prime $`p`$ assumes only U. For a fixed embedding $`\iota_p\colon\overline{\mathbb{Q}}\hookrightarrow\mathbb{C}_p`$ and the logarithm given by the series near one with $`\log_p p=0`$, U asserts that any finite list of rationally independent logarithms of global units of $`E`$ is algebraically independent over $`\iota_p(\overline{\mathbb{Q}})`$.

When the fixing subgroup meets $`Ac`$, the rank is a minimum of sums of character ranks and a pair count, less a correction of zero or one. The least minimizer detects the correction on all slices simultaneously.

For the field fixed by $`c`$, prime slice order, order one or cyclic interval slices give a closed formula. Every odd composite slice order admits unbounded rank gaps at identical slice sizes as the number of slices grows.

For every reflection subfield we give the exact minimum at each row count, including zero, without a cyclicity restriction. We minimize over embedding sets, which need not be unions of whole places at a prescribed prime.

For cyclic $`A`$ with $`c`$ acting by inversion, every subfield has full possible rank on every embedding set.

## Exactly what is assumed

The sole conjectural input is the global-unit case of [Theorem 1.1, lines 199–211](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/build/main.tex#L199-L211), `thm:padic-logarithms`, family 382. We checked the source file `preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/build/main.tex` at `openai/math` commit `25d68c071b4859f800ddbe07a3d51f37830104d2`. Its 353,925 bytes give Git blob `aff3fd1bd22cec020fe20724e7f83ce46ab4d414` and SHA-256 `dd6de4c3a95a5da486217122971425c2b0197d088c560a6e9a50491f53c12ab4`.

- [Arithmetic.U](lean/Ranks/Padic.lean) uses $`\mathbb{C}_p`$, the embedding of the algebraic closure of $`\mathbb{Q}`$ and its induced scalar structure. Both independence predicates concern the same finite list of unit logarithms. No assumption concerns the rank of a selected matrix.
- Proposition 2.1 uses the rational equivariant Dirichlet isomorphism. Its integral coordinates and lifts are `Lattice`. A basis of units modulo torsion and the local injectivity of the logarithm on a small subgroup are explicit classical data. Lean proves independence for the chosen lifts, writes the logarithm as one functional and proves the maximal-rank specialization by minors. The Galois action, subfield units and embedding labels are formalized.
- Proposition 2.2 takes the classical product of completions, compatible local logarithms, the rationalized image of the unit closure and the ray exact sequence as `LocalData`. Lean derives invertibility of the evaluation matrix and both dimension identities. Real sign groups have finite order even when $`p=2`$. The arbitrary-set minimum in Theorem 3 carries no assertion of attainability by whole places at a fixed nonsplit prime.
- The existence argument uses primes in progressions, the Gaussian ray presentation at an inert and a split prime and the infinitude of completely split primes. The ray data precede the two target quotients. Lean constructs the simultaneous quotient, its fixed field, the conjugation action and the place selections. These classical inputs and their mathematical justification are described in Sections 2, 5.4 and 8.

All classical data and U enter as arguments. The four finite theorems use Lean and Mathlib alone. The arithmetic formalization verifies implications from the listed data. It does not reprove class field theory, Dirichlet's theorems or U.

## Mathematical checks

1. **Theorem 1.** Keep the global constant during symmetry reduction. The least minimizer is invariant under multiplication by characters of the slice quotient. A self-inverse character outside $`D`$ has a fiber of paired lifts, with no singleton left over. After reduction, deletion costs one precisely when the constant survives the independence test on every slice. The zero vector on an empty slice fails the test.
2. **Theorem 2.** The prime Fourier determinant argument is internal, as is the interval Vandermonde argument. At $`m=1`$ the answer is $`\min(t,h-1)`$. For an odd composite $`m=de`$ with $`d,e>1`$, the coefficient of the number of lifted characters is negative. The annihilator of the order-$`d`$ subgroup attains the lower bound. A nonconstant lift then supplies the constant on each small coset. At $`m=9`$, $`h=6`$ the two ranks are 29 and 28. The difference can be zero for some small choices and is unbounded along the family in Section 5.3.
3. **Theorem 3.** Both the complex projection proof and the translation proof of the Fourier rectangle bound are formalized. The latter applies over the stated general field. The two lower bounds distinguish the loss of the constant. The proof includes $`d=1,2`$, $`f=1`$, $`k=0`$ and $`k=fM`$. One selection attains all required upper estimates.
4. **Theorem 4.** For a rotation quotient of order $`N`$, the smaller block has size $`s`$ with $`2s\le N-1`$ after reducing to at most $`N-1`$ rows. The frequencies from 1 through $`s`$ avoid their negatives. Equality of signed exponent patterns forces the unique supplying subset. A specialization before division gives the same pair of Vandermonde blocks. Reciprocal variables remain dependent. Reflection subgroups use Theorem 3. For odd $`n`$ divisible by seven the archimedean maximum is $`5n/7`$ and the generic rank is $`6n/7`$.

As a separate finite check, matrix elimination in characteristic 1,063,441 reproduced the formula on 2,466 ordinary, 8,852 shifted and 66,560 noncyclic selections and the two order-nine ranks. The dihedral calculation covered 15,516 minors. Additional enumerations covered 1,296 integral composite profiles, 282,057 integer bounds and 139,860 Laplace supports, including the empty choice. These computations are diagnostics. The proofs use no numerical certificates.

## Literature boundary

The 24 December 2026 search covered 17,973 December arXiv records available through 23 December, including 1,365 tagged math.NT, 8,723 Hexagon entries through 2612.06873, 4,110 Palomar entries, and 50 papers and 1,590 problems on ProofXiv. This finite search found no matching treatment of all four evaluations. It does not establish priority.

- [Nelson](https://arxiv.org/abs/1308.4637v1), Theorem 6.1, Corollary 7.4 and Theorem 7.12, gives the archimedean comparison, conjugate-pair bound and CM equality under the hypotheses discussed in Section 1.4. [Dasgupta and Kakde](https://arxiv.org/abs/2408.08178v1) formulate the structural-rank and matrix coefficient conjectures. [Gras](https://arxiv.org/abs/1904.10707v3), equation (1.4), gives the local logarithm deficit.
- The [selected-place corollary](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/build/main.tex#L6291-L6392) already gives the generic invariant-augmentation formulation and special cases for unions of places. The [proper-minor theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/build/main.tex#L7196-L7227) concerns a different matrix formed from local norms of prime-ideal generators. We use neither as an input. We assume no complex Schanuel statement, Gross–Kuz'min statement or conjectural rank comparison.
- [Ganz](https://hexagonmath.org/abs/2612.01545v1), Theorem 7.1 and Chapter 8, treats computability, submodular bounds, rational minimizing spaces and proportional estimates. No novelty is claimed for those tools, the generic formulation or the totally real and CM cases.
- [Oussa and Sheehan](https://arxiv.org/abs/1705.00085v1), Theorem 1, concerns the dihedral permutation representation. [Malikiosis and Oussa](https://arxiv.org/abs/1909.06223v2), Theorems 10–12, treats full-spark representations and frame constructions. Section 7 uses the augmentation, covers both parities and descends through every fixing subgroup.

## Verification record

- **Toolchain.** Lean 4.24.0 and Mathlib v4.24.0. The isolated source build produced 2,860 Mathlib objects. An independent import walk and the kernel environment agreed exactly on 29 direct imports and 2,842 Mathlib modules in the transitive closure. The other 18 were unused. No project module was present on the library path for kernel replay.
- **Library cross-check.** Five initial staged objects differed in bytes from the source build, four on the final import path. For each, two additional fresh builds with one and two threads agreed with the source build. Both Windows runs used the newly built closure.
- **Clean runs.** Windows PowerShell 5.1 and PowerShell 7.7 each rebuilt all 100 proof modules plus `Conventions` in a new empty directory with `--trust=0 -DwarningAsError=true`. Each matched all 108 entries in [files.sha256](lean/files.sha256) before and after compilation and reproduced [verify.log](lean/verify.log) byte for byte. No refresh option was used. Reproduction commands are in the [Lean guide](lean/README.md).
- **Coverage.** [Check.lean](lean/Check.lean) lists 203 definitions and checks 486 named results and their foundation lists. [Kernel.lean](lean/Kernel.lean) replayed 1,462 distinct declarations with 1,041 theorem entries before folding two exact repeats. The repeated names `UnitRank.turn.eq_1` and `UnitRank.charFintype.congr_simp` had matching universe parameters, types and values. The union of foundations is exactly `[propext, Classical.choice, Quot.sound]`.
- **Dependency audit.** Of 486 named results, 12 reference `Arithmetic.U` directly or transitively. They are `Arithmetic.rational`, `Article.actual` and the `Frame` results `peak`, `full`, `reflect`, `center`, `sharp`, `minimum`, `dihedral`, `paired`, `sample_rank` and `composite_places`. The four generic statements, `Article.two_gap`, `realize`, `split_selection` and `LocalData.place_dimensions` are independent of U.
- **Paper.** Three offline builds in empty directories used Tectonic 0.17.0, `SOURCE_DATE_EPOCH=1797724800` and the [published commands](paper/README.md). The executable and both PowerShell hosts produced the same 16-page A4 file with zero warnings, missing characters, underfull or overfull boxes. All pages were inspected visually. All 36,669 glyph placements had embedded glyphs and Unicode mappings. The 22 bookmarks and 77 internal links resolved to valid destinations.
- **Consistency.** The five scope paragraphs match verbatim in the paper, both guides, [Conventions.lean](lean/Conventions.lean) and this audit. The paper uses them twice. Extracted PDF text agreed in the abstract and the corresponding theorem sections after normalization. All 45 declaration names in the paper matched the formal sources. A local Markdown and strict KaTeX check compares each math expression before and after HTML decoding. This check uses no hosting service.

## File integrity

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| [paper/main.tex](paper/main.tex) | 54,716 | `9d4c5427469f98b5b9814e6682ff3d2be65cc9eaf5ca8a07f8ff3115ea943832` |
| [paper/main.pdf](paper/main.pdf) | 174,926 | `cad75926380f047acd9bd74a89852b2f2ba3a0d8052cc4e2e3cb0d5b9adb8ee8` |
| [lean/verify.log](lean/verify.log) | 263,118 | `c11a4d6c2e94bc0d25ab7be74afff8b07e578721fa217efc4d345b60e96d15cb` |
| [lean/files.sha256](lean/files.sha256) | 9,208 | `04492e7fd5dc939f09657ac0f9269b01e3f587e13f28a66d423b7828bcf2260e` |

[MANIFEST.sha256](MANIFEST.sha256) covers the paper, the full proof tree, this audit and the [third-party notices](THIRD_PARTY_NOTICES.md). The manifest excludes itself. Paths are relative and text files use UTF-8 with LF endings.
