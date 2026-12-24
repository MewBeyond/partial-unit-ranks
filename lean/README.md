# Ranks of unit logarithms on selected embeddings

[Statements and conventions](Conventions.lean) · [Paper](../paper/main.pdf) · [Audit](../AUDIT.md) · [Verification transcript](verify.log)

## Scope

Let $`E/\mathbb{Q}`$ be finite Galois with group $`A\rtimes\langle c\rangle`$, where $`A`$ is abelian and complex conjugation $`c`$ has order two. For every subfield and every subset of its embeddings we study the generic rank on the invariant augmentation. The generic results over algebraically closed fields of characteristic zero and the realization of the groups and row sets are unconditional. Equality with actual unit logarithm ranks at a prime $`p`$ assumes only U. For a fixed embedding $`\iota_p\colon\overline{\mathbb{Q}}\hookrightarrow\mathbb{C}_p`$ and the logarithm given by the series near one with $`\log_p p=0`$, U asserts that any finite list of rationally independent logarithms of global units of $`E`$ is algebraically independent over $`\iota_p(\overline{\mathbb{Q}})`$.

When the fixing subgroup meets $`Ac`$, the rank is a minimum of sums of character ranks and a pair count, less a correction of zero or one. The least minimizer detects the correction on all slices simultaneously.

For the field fixed by $`c`$, prime slice order, order one or cyclic interval slices give a closed formula. Every odd composite slice order admits unbounded rank gaps at identical slice sizes as the number of slices grows.

For every reflection subfield we give the exact minimum at each row count, including zero, without a cyclicity restriction. We minimize over embedding sets, which need not be unions of whole places at a prescribed prime.

For cyclic $`A`$ with $`c`$ acting by inversion, every subfield has full possible rank on every embedding set.

## Reading the formal statements

The namespace is `UnitRank`. A label $`(i,x)`$ denotes $`x c^i`$. Composition acts on the left, so the embeddings of a fixed field have labels modulo its fixing subgroup on the right. The dual group is written additively. Its zero indexes the constant character. The subgroup $`C`$ is the slice group and $`J`$ indexes its cosets. For an atlas of these cosets, `Atlas.splitRows` and `Atlas.layout` are inverse operations.

| Paper | Unconditional entry points | Unit-logarithm application under U |
| --- | --- | --- |
| Theorem 1 | `Article.one`, `Motion.on_center`, `Answer.formula` | `Frame.reflect`, `Frame.center` |
| Theorem 2 | `Article.two`, `composite`, `nine_six`, `Article.two_gap` | `Frame.sharp`, `Frame.composite_places` |
| Theorem 3 | `Article.three`, `Spectrum.worst_rank` | `Frame.minimum` |
| Theorem 4 | `Article.four`, `laplace`, `seven_gap` | `Frame.dihedral`, `Frame.paired` |

`Maximum` proves an upper bound and exhibits an attaining specialization over the indicated field. At the matrix level this equals rank in independent indeterminates by the nonvanishing minor criterion over an infinite field. [Peak](Ranks/Peak.lean) also proves that an algebraically independent specialization of a rational matrix pencil realizes this maximum over every characteristic-zero field.

[Selection](Ranks/Selection.lean) treats the linear choice problem. [Symmetry](Ranks/Symmetry.lean) and [Reduction](Ranks/Reduction.lean) compress the minimizing family before removing the constant. If $`M=|C|`$, $`d=|D|`$ and $`f=|J|`$, the integer cost of an admissible set $`W`$ is

```math
R(W)=\frac{f(M-d-|W|)}{2}+\sum_{j\in J}d_j(W).
```

Here $`d_j(W)`$ includes the constant. The numerator of the first term counts twice the unused pairs. The correction is computed only after minimization. An empty slice prevents a loss.

[PrimeMinor](Ranks/PrimeMinor.lean) derives prime Fourier nonvanishing by monic remainders and a confluent evaluation. [Projection](Ranks/Projection.lean) proves the complex rectangle estimate by Bessel's inequality. [Translate](Ranks/Translate.lean) proves its field-independent version by translating a basis. [Laplace](Ranks/Laplace.lean) both isolates the two blocks by specialization and proves uniqueness of the signed exponent pattern. This keeps the two uses of reciprocal frequencies dependent.

## Arithmetic boundary

[Padic](Ranks/Padic.lean) defines `Arithmetic.U` using the completed algebraic closure of the local field and an algebra structure induced by the chosen embedding. The sole conjectural input is the global-unit restriction of [Theorem 1.1, lines 199–211](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/build/main.tex#L199-L211), Git blob `aff3fd1bd22cec020fe20724e7f83ce46ab4d414`. Neither a rank identity nor a result about selected places is included in U.

- `Frame` gives the actual Galois labelling and complex conjugation. `Fundamental` is a basis modulo torsion. [CutField](Ranks/CutField.lean), [Embeddings](Ranks/Embeddings.lean) and [UnitsDescent](Ranks/UnitsDescent.lean) recover intermediate fields, their embeddings and their units.
- `Lattice` gives integral coordinates after clearing the two denominators of the equivariant Dirichlet isomorphism and its inverse. `LocallyFaithful` is the local logarithm's injectivity on a small subgroup pulled back to global units. These are classical data. [Anchor](Ranks/Anchor.lean) deduces rational independence. `Article.actual` compares the actual selected matrix with the generic maximum for any transversal.
- `LocalData` describes the product of local fields at the selected places, its projections, the logarithm and the rationalized exact sequence. [Separability](Ranks/Separability.lean) derives the requisite change of basis. [Places](Ranks/Places.lean) proves both dimension identities without U.
- `Progressions`, `GaussianReciprocity` and `SplitPrimes` are classical existence inputs used only for examples. [RayMap](Ranks/RayMap.lean), [RayQuotient](Ranks/RayQuotient.lean) and [FieldAction](Ranks/FieldAction.lean) construct the quotient from residue data, including the induced conjugation. [Realization](Ranks/Realization.lean) and [SplitPlaces](Ranks/SplitPlaces.lean) keep these existence results independent of U. All arithmetic inputs are arguments, with the constructions of the classical data explained in the paper.

## Reproduction

Use Lean 4.24.0 and the compiled modules of Mathlib v4.24.0 and its dependencies. Set `LEAN_PATH` to the library directories alone, or pass the same search string as `-MathlibPath`. Use the platform path separator between directories. Keep this source directory free of compiled objects. From this directory in Windows PowerShell 5.1 or PowerShell 7.7, run

```powershell
.\verify.ps1 -Jobs 4 -Threads 2
```

The optional `-Lean` argument selects the compiler executable. The script also accepts `-HashesOnly` for a quick integrity check. A normal run checks [files.sha256](files.sha256), creates a new empty build directory outside the sources, and compiles all 100 modules in `Ranks` followed by `Conventions` with `--trust=0 -DwarningAsError=true`. Parallel scheduling changes only the progress display. The recorded order is fixed.

[Check.lean](Check.lean) prints definitions, theorem types and the transitive foundation list for every named theorem and lemma, in source order within each module. The verifier independently enumerates these names. [Kernel.lean](Kernel.lean) runs with the build directory removed from the library search path. It reads the project objects as data, replays the declarations against a fresh library environment at trust level zero and checks the union of their foundations against exactly `[propext, Classical.choice, Quot.sound]`.

The verifier requires byte equality with the committed UTF-8, LF transcript, checks the source inventory again and removes its temporary build directory. It has no mode for overwriting the reference transcript. The file list includes the transcript itself and excludes only the list.
