# Erdős problem #361 in Lean 4

**An asymptotic formula for sets avoiding a prescribed subset sum**

Zhong Zhuang · Shisheng Li · Haijiao Cai · Xicheng Yang

[The statement](E361/Erdos361Final/Statement.lean) · [The proof](CoreJia/Erdos361Unconditional.lean) · [Independent challenge](Challenge.lean) · [Verification workflow](.github/workflows/palomar.yml)

## The result

Fix a real number $c>0$. Among the subsets of $\{1,\ldots,\lfloor cn\rfloor\}$, how large can a set be if no selection of its elements sums to $n$? Write $F_c(n)$ for this maximum. The answer to [Erdős problem #361](https://www.erdosproblems.com/361) depends on which small integers divide $n$.

For $n\ge 1$ write $q(n)$ for its least positive nondivisor. For a prime $p$, define the residue staircase $P_p$ and the interval envelope $S$ by

```math
P_p(d)=\frac{1}{p}\sum_{j=0}^{p-2}\max\left(0,d-\frac{j}{p-1}\right),
\qquad
S(d)=\sup_{k\ge 1}\lambda\left([0,d]\cap\bigcup_{j\ge 1}\left(\frac{j}{k+1},\frac{j}{k}\right)\right).
```

Here $\lambda$ is Lebesgue measure and $j,k$ are integers. On the lower half of the unit interval, the competing constructions are multiples of $q(n)$, a staircase of residue classes, and a family of intervals. Their best contribution is

```math
M'_n(d)=\max\left\{\frac{d}{q(n)},\ \sup_{p\text{ prime},\ p\nmid n}P_p(d),\ S(d)\right\}
\qquad (0<d\le 1/2).
```

Define the main term $\Gamma_n(c)$ by the following three rules.

* For $0<c\le 1/2$, use $M'_n(c)$.
* For $1/2<c<1$, use $c-1/2+M'_n(1-c)$.
* For $c\ge 1$, use $c-1/2$.

**Theorem.** For each fixed $c>0$,

```math
\lim_{n\to\infty}\left(\frac{F_c(n)}{n}-\Gamma_n(c)\right)=0.
```

The main term can vary with $n$. The limit concerns the difference of two sequences. The theorem gives no exact finite formula or uniform error bound in $c$.

## Reading the proof

The entry point is [`Erdos361Unconditional`](CoreJia/Erdos361Unconditional.lean).

```lean
theorem Erdos361.Final.erdos361_unconditional : Erdos361.Final.Erdos361Asymptotic :=
  Shortcut.WIN.erdos361_window
```

| Mathematical object | Lean declaration |
| --- | --- |
| Extremal cardinality and its normalization | `subsetSumAvoidanceNumber`, `fNorm` |
| Least positive nondivisor | `snd` |
| Residue staircase | `stair` |
| Interval envelope | `Erdos361.W0Contract.envelope` |
| Lower-half maximum | `mPrime` |
| Reflected main term | `finalMainTerm` |

The interval family in [W0](E361/W0Lean/Foundations.lean) uses an index starting at zero, so its `gamma k` corresponds to index $k+1$ above.

| Source | Role |
| --- | --- |
| [E361/Erdos361Final](E361/Erdos361Final/) | Finite problem, models, reductions and assembly |
| [E361/W0Lean](E361/W0Lean/Closed.lean) | Interval estimates and the W0 theorem |
| [CoreJia assembly](CoreJia/Shortcut/W8ASM/Assembly.lean) | Combines the small-cutoff, zero-mass, upper-window and lower-window arguments |
| [Small indices](CoreJia/Shortcut/W8T/R8General/Main.lean) | Finite cyclic inequalities for the lower windows |
| [Three/Sound](CoreJia/Shortcut/W8T/R8General/Three/Sound.lean) | Converts missing positions and pairs with different reflection centers into a bound for a whole branch |
| [Window assembly](CoreJia/Shortcut/WIN/Close.lean) | Combines the layered inequality with the remaining estimates |

## Build and check

The project pins Lean `v4.36.0` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the root of a checkout with Elan installed, run

```sh
lake exe cache get
lake build Erdos361Unconditional
lake comparator --config comparator.json
```

The Comparator command requires a supported Linux sandbox with bubblewrap. The [Palomar workflow](.github/workflows/palomar.yml) can be dispatched from GitHub Actions to run the full mechanical preflight for the selected commit.

[Comparator](comparator.json) compares two declarations. The first is the asymptotic theorem. The second, `Erdos361.Final.exists_nondivisor`, says every positive integer has a positive nondivisor. It justifies taking the least one in the definition of $q(n)$.

[Challenge.lean](Challenge.lean) states the target independently of the solution. Its one intentional `sorry` marks the theorem to be supplied. The 872 solution modules in [MANIFEST.tsv](MANIFEST.tsv) are separate from the challenge. The solution imports no challenge module.

The solution checks the axiom dependencies of both the main theorem and `Shortcut.W8ASM.original`. The allowed set is `propext`, `Classical.choice` and `Quot.sound`. The module replay and dependency audit for this source snapshot passed with these three axioms. The proof uses neither `sorryAx` nor auxiliary axioms from `native_decide`. Registry verification and editorial review are separate stages.

## Provenance

This development formalizes the manuscript *避开指定值的子集和的一个渐近公式 — Erdős 问题 #361 的解答* by the four authors above. It builds on the Lean archive identified as `bf5109caa` in [formalization.yaml](formalization.yaml). The revision reorganizes the proof and replaces native checks with kernel-checked certificates. It includes new support bounds and matching arguments for small indices.

The maintainer directed the revision using Codex and GPT-6. Python and SciPy assisted the search for certificates. Lean checks the resulting witnesses and their coverage. Rebuilding the proof requires no external solver. A complete independent comparison of this revision with the manuscript remains open.

## License

[Apache License 2.0](LICENSE). The Kneser and stabilizer files in [W0Lean/Vendor](E361/W0Lean/Vendor/) retain their original copyright notices.
