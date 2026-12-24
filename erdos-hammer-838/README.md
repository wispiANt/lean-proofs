# A computable leading coefficient for the minimum number of convex subsets

How few convex subsets can a planar set of $n$ points have if no three points lie on a line?
[Erdős and Hammer](https://users.renyi.hu/~p_erdos/1978-44.pdf) asked for a determination or estimate of this minimum, $F(n)$, on p. 52. After the proof of (2) on p. 53, Erdős conjectured that the logarithmic ratio has a limit. His estimate (2) already gives positive lower and upper bounds on the ratio for large $n$. With binary logarithms we prove

$$
\lim_{n\to\infty}\frac{\log_2 F(n)}{(\log_2 n)^2}=c,
\qquad \frac38\le c\le 0.45373338733412.
$$

**One program approximates $c$ to any prescribed binary precision.** On input $k$ it returns natural numbers $a,b$ with $b>0$ and $|a/b-c|<2^{-k}$. The midpoint 0.41436669366706 has certified absolute error at most 0.03936669366706. This handles $k=0,1,2,3,4$ immediately. For larger inputs the program uses an exhaustive search. Its termination proof gives no practical runtime estimate. The exact coefficient, the finite minima in general and a convergence rate remain open in this account.

## What is counted

A subset is in convex position if each of its points lies on a line with every other point of the subset strictly on one side. Points of the ambient configuration may lie inside the hull. The paper separately asks about empty polygons, denoted by $h(n)$. The result here concerns $f(n)$.

We count the empty subset, all singletons and all pairs. For example, four points consisting of a triangle and an interior point have 15 convex subsets. Only the full set fails. Deleting subsets of size below three changes the count by $1+n+\binom n2$ and leaves this limit unchanged. Indeed every triple is convex, so the discarded term divided by the remaining count tends to zero.

## Reading the formal statement

[Challenge.lean](Challenge.lean) contains all definitions. [Solution.lean](Solution.lean) proves three theorems in the namespace `ErdosHammer`.

| Declaration | Meaning |
|---|---|
| `limit_exists_computable_bounds` | In each complete ordered field one coefficient works for every admissible count and logarithm. A single program in the stated language works for all precisions. |
| `real_numbers_exist` | The ordered field and completeness requirements have a model. |
| `least_count_and_log_exist` | In each such field there are counts and logarithms satisfying the predicates. |

A list without repetitions represents the configuration. Every subset occurs once as a sublist in the induced order. The field has the least-upper-bound property. For positive $n,q$ the comparison $p/q\le L(n)$ means exactly $2^p\le n^q$, with $p$ natural. The value at zero is immaterial. Convergence uses the usual eventual inequalities for each positive error. Computation uses recursive functions on finite binary trees with a depth bound supplied existentially per input. A translation from the proof library's evaluation relation to this interpreter is proved in Lean. Equivalence to other models of computation is outside the formal statement.

See the [informal proof](informal-proof.md) for the counting argument, finite certificate and stopping rule.

## Earlier work and provenance

[Howe, Huffman, Kohlmeyer and Kruer](https://github.com/Ghuffy1/erdos-838/blob/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.pdf) proved convergence and gave a one-sided estimate. See Theorem 1, Proposition 6 and Section 8. The [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjectures/ErdosProblems/838.lean) includes the limit question. [Qin Zhao](https://github.com/Drag0ndddd1118/jsp-000694-formalization/blob/1c3a5374356c07bbdb8499d75fa7e12dd324e2fb/JSP694/Main.lean#L622-L632) formalized convergence with natural logarithms. Multiplication of that coefficient by $\log 2$ converts its bounds to $1/8$ and $1$.

[Nikol Savova](https://github.com/NikolSavova/erdos-838-convex-subsets/blob/52159227983814f01cddb6478234eba2b8d3af15/paper/main.tex) proved an upper bound of $1/2$ for the limsup in Theorem 1.1. [Carlos Ibáñez Sánchez](https://zenodo.org/records/25490913) gave an upper bound below 0.466 and a lower bound of $3267/13000$ in two notes in the same deposit. The lower-bound note builds on the two-resolution covering argument of Cinna Davis and collaborators. Their [earlier work](https://github.com/1337isnot1337/solved-conjectures/blob/2ced98d1201999cb23bfea6cda4767d712fa2ce2/research/erdos-hammer-838/LOWER.md) reports a lower bound of $1056250/4215849$. That work credits [Hu, Shao and Shen](https://arxiv.org/abs/2611.29344) for path selection and hull joining. Section 2 of our [proof account](informal-proof.md) explains how a weighted count on shifted grids yields $3/8$. We make no claim of priority.

For small configurations, [Rohan Arun](https://doi.org/10.5281/zenodo.24398279) reports exact minima for 12 through 14 points and discusses Savova’s earlier cases. The accompanying [Lean checks](https://github.com/rohanarun/erdos-838-convex-polygon-minima/blob/c3010080162c8424880222f6b0f0ff7aa5800f9f/lean-sources/Witness13.lean) include a 13-point witness. These finite counts exclude subsets of size below three. They do not enter the limit proof.

| Files | Origin and changes |
|---|---|
| `Challenge.lean`, `Solution.lean` | Written for this package. The proof transports the library result and translates programs. |
| `Erdos838/`, `EH25/`, `EH26/` | Project proofs, converted to Lean modules. Selected helpers are public so that exposed definitions can use them. The certifying extractor runs as metaprogramming code. |
| `EH838Round87/`, `EH838Round88.lean` | Project estimator and upper bound, including generated graph data and schedule. The entry point retains the unconditional argument. Lean checks the data independently of the search. |

This package uses no code from the cited formalizations and has no external Lake dependencies. The [repository root](https://github.com/wispiANt/lean-proofs) supplies the Apache-2.0 licence.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review checked the Lean formalization against the source question and proof account.

No human mathematical review is claimed.

## Verify

Use Lean 4.37.1 with its bundled Lake and kernels. No Mathlib checkout is required.
From the repository root, with Python 3, PyYAML and bubblewrap available, run

```sh
export LEAN_NUM_THREADS=2
scripts/check-challenge.sh erdos-hammer-838
(cd erdos-hammer-838 && lake build)
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py erdos-hammer-838
scripts/verify-comparator.sh erdos-hammer-838
```

Only Challenge contains intentional proof placeholders. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
