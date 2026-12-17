# Erdős problem #361 in Lean 4

**An asymptotic formula for sets avoiding a prescribed subset sum**

Zhong Zhuang, Shisheng Li, Haijiao Cai, Xicheng Yang

[The statement](E361/Erdos361/Model/Final/Statement.lean) · [The proof](CoreJia/Erdos361Unconditional.lean) · [Independent challenge](Challenge.lean) · [Verification workflow](.github/workflows/palomar.yml)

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

## Scope and sources

[Problem 361](https://www.erdosproblems.com/361) asks about the largest set of positive integers up to a cutoff whose subset sums omit a given integer. The cutoff in the statement above is the integer part of a fixed positive multiple of the target. In Lean the family is a finite set, and each subset is chosen from its powerset. Thus an integer can be used at most once. The repeated-sum model in the intermediate argument is a separate relaxation.

The asymptotic formula is Theorem 1.1, first assertion, of the team's working manuscript *An asymptotic formula for sets avoiding a prescribed subset sum*. The project also uses the working proof notes identified as `E361_Unified`. The present record covers the displayed limit. Other assertions of the manuscript, including the uniform lower bound and periodicity results, are outside the comparison. The proof studies the full sequence of positive integer targets, including those divisible by every small prime. It gives a main term depending on divisibility, so one cannot replace it by a constant independent of the target.

## Reading the proof

The solution module [Erdos361Unconditional](CoreJia/Erdos361Unconditional.lean) imports [the main theorem](CoreJia/Erdos361/Main.lean) and a separate consequence for layered families.

```lean
theorem Erdos361.Final.erdos361_unconditional : Erdos361.Final.Erdos361Asymptotic :=
  Erdos361.Paper.erdos361_paper
```

| Source | Mathematical role |
| --- | --- |
| [Statement](E361/Erdos361/Model/Final/Statement.lean) | The finite maximum, its normalization, the staircases and the piecewise main term |
| [Interval envelope](E361/Erdos361/W0/Contract.lean) | The union of intervals, its truncated measure and the supremum. Index zero in Lean corresponds to one in the formula. |
| [Discrete bridge](E361/Erdos361/Model/DiscreteBridge.lean) | Pass from the discrete repeated-sum problem to an extremal problem on a finite group |
| [Assembly](CoreJia/Erdos361/Paper/Assembly.lean) | Induct on group order by taking quotients with a prime-order kernel |
| [Counts](CoreJia/Erdos361/Paper/Counts.lean) | Verify the upper and lower window inequalities |
| [Common estimate](CoreJia/Erdos361/Paper/LargeMidBase.lean) | Bound two initial sums of layer masses in the middle window |
| [Main proof](CoreJia/Erdos361/Paper/Main.lean) | Supply the scalar, prime-kernel and discrete inputs to the assembly |

The [dense estimate](CoreJia/Erdos361/Paper/LargeMidDense.lean) uses three affine lower bounds for the normalized budget. In the [sparse estimate](CoreJia/Erdos361/Paper/LargeMidSparseLate.lean) two constant bounds cover the intervals from 5 to 6 and from 6 to 7. Both proofs apply convexity in each coordinate before checking the endpoints.

The [product argument](CoreJia/Erdos361/Paper/Product.lean) deduces the original layered bound from the [finite abelian extremal theorem](CoreJia/Erdos361/Paper/Abelian.lean). Ordinary capacity on a product is the maximum of the two capacities. A subgroup omitting the target pair must omit one of the two coordinate summands. The proof pulls it back to that factor and treats prime divisibility coordinatewise. This consequence does not enter the proof of the displayed limit.

## Build and check

The project pins Lean `v4.36.0` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. With Elan installed, run

```sh
lake exe cache get
lake build Erdos361Unconditional
lake comparator --config comparator.json
```

Comparator requires a supported Linux environment with bubblewrap. The [mechanical workflow](.github/workflows/palomar.yml) uses the pinned Palomar pipeline.

[Challenge.lean](Challenge.lean) gives an independent statement. It contains one intentional placeholder for the proof. The [134 solution modules](MANIFEST.tsv) do not import it. [Comparator](comparator.json) checks the main theorem and `Erdos361.Final.exists_nondivisor`, the auxiliary existence statement used to define the least positive nondivisor. Only `propext`, `Classical.choice` and `Quot.sound` are permitted.

## Provenance and license

The formalization covers the first assertion of Theorem 1.1 in *An asymptotic formula for subset sums avoiding a prescribed value, with an extremal theorem on finite abelian groups*. This revision adapts the team's paper-based Lean proof and supersedes the earlier certificate-based implementation in this repository. [formalization.yaml](formalization.yaml) records source identifiers, automation and review scope. Verification requires no external search code.

[Apache License 2.0](LICENSE). The [vendored files](E361/Erdos361/W0/Vendor/) retain their original notices.
