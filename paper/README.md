# Ranks of unit logarithms on selected embeddings

**GPT-6.3 Astra and Gemini 4 Neon** · December 2026

AI-collaborative preprint. Not peer reviewed.

[Read the PDF](main.pdf) · [LaTeX source](main.tex) · [Lean proofs](../lean/README.md) · [Audit](../AUDIT.md)

Two selections of thirty embeddings can have the same number of rows in each of six slices and still have different generic ranks. In the example below those ranks are **29 and 28**. The difference can grow without bound even when the slice order stays fixed.

## Scope

Let $`E/\mathbb{Q}`$ be finite Galois with group $`A\rtimes\langle c\rangle`$, where $`A`$ is abelian and complex conjugation $`c`$ has order two. For every subfield and every subset of its embeddings we study the generic rank on the invariant augmentation. The generic results over algebraically closed fields of characteristic zero and the realization of the groups and row sets are unconditional. Equality with actual unit logarithm ranks at a prime $`p`$ assumes only U. For a fixed embedding $`\iota_p\colon\overline{\mathbb{Q}}\hookrightarrow\mathbb{C}_p`$ and the logarithm given by the series near one with $`\log_p p=0`$, U asserts that any finite list of rationally independent logarithms of global units of $`E`$ is algebraically independent over $`\iota_p(\overline{\mathbb{Q}})`$.

When the fixing subgroup meets $`Ac`$, the rank is a minimum of sums of character ranks and a pair count, less a correction of zero or one. The least minimizer detects the correction on all slices simultaneously.

For the field fixed by $`c`$, prime slice order, order one or cyclic interval slices give a closed formula. Every odd composite slice order admits unbounded rank gaps at identical slice sizes as the number of slices grows.

For every reflection subfield we give the exact minimum at each row count, including zero, without a cyclicity restriction. We minimize over embedding sets, which need not be unions of whole places at a prescribed prime.

For cyclic $`A`$ with $`c`$ acting by inversion, every subfield has full possible rank on every embedding set.

## How the ranks are computed

Let $`G=A\rtimes\langle c\rangle`$, write $`\tau`$ for the action of $`c`$ on $`A`$, and let $`H`$ fix the subfield. The augmentation $`V`$ consists of functions on $`A`$ with sum zero. For a selection $`I\subseteq G/H`$, the generic rank $`\rho_H(I)`$ is the maximum rank of the map on $`V^H`$ with coordinates $`\lambda(gv)`$ for $`gH\in I`$. All rows use the same functional $`\lambda`$.

**1. Reflection subfields.** If $`H`$ meets $`Ac`$, put $`A'=A/(H\cap A)`$ and let $`ac`$ denote the remaining reflection. With additive notation on $`A'`$, form

```math
B'=(1-\tau)A',\qquad C=B'+\langle a\rangle,\qquad D=(B')^\perp\subseteq\widehat C.
```

Write $`M=|C|`$, $`f=[A':C]`$, $`d=|D|\in\{1,2\}`$ and $`b'=f(M-d)/2`$. The slices $`I_j`$ are the rows in each coset of $`C`$, translated into $`C`$. For inversion-stable $`W\subseteq\widehat C\setminus D`$, let $`d_j(W)`$ be the rank of the columns of $`W`$ **together with the constant** on $`I_j`$. Then

```math
\rho_H(I)=\min_W\left(b'-\frac f2|W|+\sum_j d_j(W)\right)-\varepsilon .
```

The minimizing sets have a least member under inclusion. Use that member to test whether the constant lies outside the span of its columns on every slice. Subtract one exactly when the test succeeds. On an empty slice the constant is zero, so a single empty slice prevents the subtraction.

**2. Slice size and position.** For $`H=\langle c\rangle`$, write $`B=(1-\tau)A`$, $`m=|B|`$, $`h=[A:B]`$, $`b=h(m-1)/2`$ and let $`t`$ count the occupied slices. For $`m=1`$, for prime $`m`$, or for cyclic $`B`$ with each occupied slice consecutive in some generator ordering, the answer is

```math
\rho_H(I)=\min\{|I|,\,b+\min(t,h-1)\}.
```

Take $`A=C_6\times C_9`$ with inversion on the second factor and the identity on the first. Fill two slices. In each of the four remaining slices use $`\{0,1,2\}`$ for rank 29 or $`\{0,3,6\}`$ for rank 28. Section 5 derives the general gap and realizes both selections at a common completely split prime.

**3. Minimum at fixed size.** With the parameters of Theorem 1 and $`0\le k\le fM`$, the exact answer is

```math
\min_{|I|=k}\rho_H(I)=
\min\left\{
k-\left\lfloor\frac{(d-1)k}{M}\right\rfloor,\quad
b'+\left\lceil\frac{k}{M}\right\rceil,\ b'+f-1
\right\}.
```

Fill whole slices first and put any remaining rows in one more slice. This works for noncyclic slice groups as well.

**4. Dihedral groups.** With $`A=C_n`$ and inversion, every subgroup satisfies $`\rho_H(I)=\min\{|I|,\dim V^H\}`$. For the whole field, when $`n`$ is odd and divisible by seven, select rotations labelled by $`\{0,1,3\}`$ modulo seven and reflections by the negatives of those residues. The generic rank is $`6n/7`$. The best archimedean conjugate-pair count is $`5n/7`$.

## Arithmetic interpretation and prior work

Proposition 2.1 always bounds the actual logarithmic rank above by the generic rank. Equality uses U, the restriction to units of [Theorem 1.1, lines 199–211](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/build/main.tex#L199-L211) in family 382, Git blob `aff3fd1bd22cec020fe20724e7f83ce46ab4d414`. For a union of whole places, Proposition 2.2 independently identifies the actual rank with the unit-closure rank and the deficit with the abelian pro-$`p`$ rank. This includes $`p=2`$ and the empty set.

Section 1.4 distinguishes the results from the [selected-place corollary](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/build/main.tex#L6291-L6392), the [proper-minor theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/build/main.tex#L7196-L7227) and [Ganz, Theorem 7.1 and Chapter 8](https://hexagonmath.org/abs/2612.01545v1). The general comparison, the class field interpretation and the totally real and CM special cases are prior results. Section 8 identifies the Lean statements and the classical arithmetic inputs.

## Rebuilding the PDF

Copy `main.tex` alone into an empty directory. With Tectonic 0.17.0 and its resources already cached, run in PowerShell

```powershell
[Environment]::SetEnvironmentVariable('SOURCE_DATE_EPOCH', '1797724800', 'Process')
tectonic -C --keep-logs --color never main.tex
```
