# MobiusHeisenberg

This repository is a Lean 4 formalization of a mathematician's unpublished manuscript, whose main result is a
Möbius disjointness theorem for skew products on the Heisenberg nilmanifold, proved from the
[references below](#references). The Lean proofs were written by an internal version of **Step 5**.

## The main result

Let $`G = \mathrm{UT}_3(\mathbb{R})`$ be the Heisenberg group of real upper triangular $`3 \times 3`$ matrices with ones on the
diagonal, and write

```math
(x, y, z) = \begin{pmatrix} 1 & x & z \\ 0 & 1 & y \\ 0 & 0 & 1 \end{pmatrix}.
```

Let $`\Gamma = \mathrm{UT}_3(\mathbb{Z})`$ be the subgroup of integer matrices, $`Y = \Gamma \backslash G`$ the Heisenberg nilmanifold of right
cosets $`\Gamma g`$, and $`\mathbb{T} = \mathbb{R}/\mathbb{Z}`$ the circle. Given 1-periodic functions $`a, b, c : \mathbb{R} \to \mathbb{R}`$, let
$`\varphi(t) = (a(t), b(t), c(t)) \in G`$, and for $`\alpha \in \mathbb{R}`$ define the skew product $`T_\alpha`$ on $`\mathbb{T} \times Y`$ by

```math
T_\alpha(t, \Gamma g) = (t + \alpha,\ \Gamma g\,\varphi(t)).
```

Let $`T_\alpha^m`$ be its $`m`$-th iterate, $`\mu`$ the Möbius function, and $`C(\mathbb{T} \times Y)`$ the space of continuous
complex-valued functions on $`\mathbb{T} \times Y`$.

> **Theorem 1.** If $`a, b, c`$ are real analytic and 1-periodic, then for every $`F \in C(\mathbb{T} \times Y)`$
>
> ```math
> \lim_{N \to \infty}\ \sup_{\alpha \in \mathbb{R}}\ \sup_{x \in \mathbb{T} \times Y}\ \left| \frac{1}{N} \sum_{m=1}^{N} \mu(m)\, F(T_\alpha^m x) \right| = 0.
> ```

In words: the skew products $`T_\alpha`$ are Möbius disjoint. Along every orbit, the values of a continuous
function are asymptotically uncorrelated with the Möbius function, uniformly in the rotation number $`\alpha`$ and
the initial point $`x`$.

## How the formalization was produced

All sessions ran in [pi](https://pi.dev).

We first had the model lay out the main results, their logical dependencies, and the external results, in a
separate file, [`OUTLINE.md`](OUTLINE.md). Before any proof was written, the author went over `OUTLINE.md`,
settling what would be proved and by which route.

Following `OUTLINE.md`, the original proof was divided into sub-proofs, each a group of statements, which were
proved by the model in separate sessions. An external harness supervised each session: it told the model to
continue when it stopped too early, and counted the work as done only once the
[Lean comparator](https://github.com/leanprover/comparator) accepted it. Finally, we assembled the proofs into
this repository and verified the whole with the comparator.

## What is proved

The seven numbered results of the manuscript (Theorem 1, Lemmas 2–6, Corollary 7) are stated in
[`Challenge.lean`](Challenge.lean) as nine theorems, Lemma 2 and Corollary 7 in two forms each, and proved in
[`Solution.lean`](Solution.lean) from the library `MobiusHeisenberg`. The statements use the definitions in
[`MobiusHeisenberg/Defs.lean`](MobiusHeisenberg/Defs.lean), and the proofs use no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`.

The seven hypotheses are not proved here. Each is a statement (`def … : Prop`) in
[`MobiusHeisenberg/External/`](MobiusHeisenberg/External) and an explicit hypothesis of the results that use it.

| Result | Statement in `Challenge.lean` | Proof | Hypotheses |
|---|---|---|---|
| Theorem 1 | `theorem_1` | [`Theorem1/Proof.lean`](MobiusHeisenberg/Theorem1/Proof.lean), [`Theorem1/Bridge/OnModelSpaces.lean`](MobiusHeisenberg/Theorem1/Bridge/OnModelSpaces.lean) | `hCop`, `hWeil`, `hGTF`, `hGTM`, `hK`, `hInv`, `hMaj` |
| Lemma 2 (removal of the periodic model) | `lemma_2`, `lemma_2_heisenberg` | [`Lemma2/Proof.lean`](MobiusHeisenberg/Lemma2/Proof.lean); estimates (6), (7), (8), (9)–(10) in `Lemma2/Eq6.lean`, `Eq7.lean`, `Eq8.lean`, `Eq10.lean` | `hCop`, `hWeil` |
| Lemma 3 (comparison for a growing observable) | `lemma_3` | [`Lemma3/Proof.lean`](MobiusHeisenberg/Lemma3/Proof.lean); (11) ⇒ (12) in [`Eq12/Proof.lean`](MobiusHeisenberg/Eq12/Proof.lean) | `hGTF`, `hGTM`, `hK` |
| Lemma 4 (the degree-two short-interval input) | `lemma_4` | [`Lemma4/Proof.lean`](MobiusHeisenberg/Lemma4/Proof.lean) | `hInv`, `hMaj` |
| Lemma 5 (Fourier reduction with a controlled transfer) | `lemma_5` | [`Lemma5/Proof.lean`](MobiusHeisenberg/Lemma5/Proof.lean), [`Heisenberg/MetricTransfer.lean`](MobiusHeisenberg/Heisenberg/MetricTransfer.lean) | — |
| Lemma 6 (one observable for every rational-period orbit) | `lemma_6` | [`Lemma6/Proof.lean`](MobiusHeisenberg/Lemma6/Proof.lean), [`Heisenberg/MetricTransfer.lean`](MobiusHeisenberg/Heisenberg/MetricTransfer.lean) | — |
| Corollary 7 | `corollary_7`, `corollary_7_gevrey` | [`Theorem1/Proof.lean`](MobiusHeisenberg/Theorem1/Proof.lean), [`Theorem1/GevreyProof.lean`](MobiusHeisenberg/Theorem1/GevreyProof.lean), [`Theorem1/Bridge/OnModelSpaces.lean`](MobiusHeisenberg/Theorem1/Bridge/OnModelSpaces.lean) | `hCop`, `hWeil`, `hGTF`, `hGTM`, `hK`, `hInv`, `hMaj` |

Numbers such as (6) and (12) are the equation numbers of the manuscript; see [`OUTLINE.md`](OUTLINE.md).

## The hypotheses

The names in the first column are those of `Challenge.lean`.

| Hypothesis | Lean statement | Source |
|---|---|---|
| `hCop` | [`coprime_moebius_character_bound`](MobiusHeisenberg/External/SiegelWalfisz.lean) | the bound for $`\sum \mu(m)\, \chi^*(m)\, 1_{(m,q)=1}`$ behind estimate (7); the manuscript derives it from Davenport's bound [1, (1.1)] |
| `hWeil` | [`quadratic_character_bound`](MobiusHeisenberg/External/Weil.lean) | the quadratic Weil bound [5, Chapter 11], for products of shifted quadratic characters |
| `hK` | [`hybrid_subpower`](MobiusHeisenberg/External/KMT.lean) | Klurman–Mangerel–Teräväinen [4, Corollary 1.6], i.e. (11), in the range of parameters used for (12) |
| `hGTF` | [`factorization`](MobiusHeisenberg/External/GreenTao.lean) | Green–Tao factorization [2, Theorem 1.19] with the conjugation and metric estimates of [1, Section 2], through estimate (14) |
| `hGTM` | [`moebius_orthogonality`](MobiusHeisenberg/External/GreenTao.lean) | Green–Tao [1, Proposition 2.1], stated for a structure `LeibmanData` packaging the filtered-nilmanifold facts used in its proof |
| `hMaj` | [`major_arc_estimate`](MobiusHeisenberg/External/MRSTT.lean) | the major-arc estimate [3, Theorem 3.1(ii)], for the weight $`1_{\mathcal{P}} * \mu`$ |
| `hInv` | [`manuscript_common_frequency_inverse`](MobiusHeisenberg/External/MRSTT.lean) | the inverse implication with a common frequency, stated in the proof of Lemma 4 |

Here $`\chi^*`$ is a primitive real Dirichlet character, $`1_{(m,q)=1}`$ the indicator of $`\gcd(m, q) = 1`$, $`\mathcal{P}`$ a set of
primes, and $`*`$ Dirichlet convolution.

The hypotheses are stated in the form in which the proofs use them, which is not always the form printed in the
source. In particular, `hInv` is not a theorem printed in [3]: it is the implication that the proof of Lemma 4
obtains by following the proofs of [3, Theorems 4.2(ii),(iii) and 4.8].

## Layout

```
Challenge.lean      the nine statements with `sorry`; imports only Defs.lean and External/
Solution.lean       the nine statements, proved
comparator.json     configuration of the Lean comparator
MobiusHeisenberg/
  Defs.lean         definitions used by the statements
  External/         statements of the hypotheses
  Heisenberg/       the Heisenberg group and nilmanifold, metrics, estimates (2), (15), (20)
  Theta/            the class Θ(N, q) of periodic character models
  Lemma2/  Eq12/  Lemma3/  Lemma4/  Lemma5/  Lemma6/  Theorem1/
OUTLINE.md          the results of the manuscript and the structure of its proof
```

## Building and checking

The project builds with Lean and Mathlib `v4.36.0-rc2`, pinned in `lean-toolchain` and `lake-manifest.json`:

```sh
lake exe cache get
lake build MobiusHeisenberg Challenge Solution
```

To check the result, run the [Lean comparator](https://github.com/leanprover/comparator), which verifies that
every theorem listed in `comparator.json` is proved in `Solution` with exactly the statement of
`Challenge.lean`, using only the three standard axioms:

```sh
lake comparator --paranoid --config comparator.json
```

`lake comparator` ships with this toolchain and requires `bubblewrap`; `--paranoid` also runs the bundled
external checkers (`leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`).

## References

1. B. Green and T. Tao, *The Möbius function is strongly orthogonal to nilsequences*, Ann. of Math. (2) 175 (2012), 541–566. arXiv:0807.1736.
2. B. Green and T. Tao, *The quantitative behaviour of polynomial orbits on nilmanifolds*, Ann. of Math. (2) 175 (2012), 465–540. arXiv:0709.3562.
3. K. Matomäki, M. Radziwiłł, X. Shao, T. Tao and J. Teräväinen, *Higher uniformity of arithmetic functions in short intervals II. Almost all intervals*, Invent. Math. 244 (2026), 967–1091. arXiv:2411.05770.
4. O. Klurman, A. P. Mangerel and J. Teräväinen, *Multiplicative functions in short arithmetic progressions*, Proc. Lond. Math. Soc. (3) 127 (2023), 366–446. arXiv:1909.12280.
5. H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53, 2004.
