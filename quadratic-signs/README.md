# Open and closed tails of centered quadratic forms in fair signs

Let $B$ be a real symmetric matrix of any finite order and let $x$ have independent uniform signs. Set $Q(x)=x^T B x-\operatorname{tr}B$.

* If $Q$ is nonzero as a function, **each strict sign has probability at least $1/8$**. Both bounds are sharp.
* For every $B$, **each closed sign has probability strictly greater than $2/15$**. This gives a lower bound of $2/15$ for the infimum. Its exact value is outside the result.

The difference is visible already for the all-ones matrix of order four. Its centered form is $(x_1+x_2+x_3+x_4)^2-4$. Two assignments are positive and eight are ties.

## Equality

The positive probability is exactly $1/8$ if and only if, for four distinct coordinates with independently chosen sign switches $y_i=\pm x_{k_i}$,

$$
Q=a(y_1y_2+y_3y_4)+b(y_1y_3+y_2y_4)+c(y_1y_4+y_2y_3),
\qquad 0<S=a+b+c,\quad 2a,2b,2c\le S.
$$

For the negative probability apply the same condition to $-Q$. The identity is pointwise on the whole cube, so unused variables and arbitrary diagonal entries are allowed.

## Question and sources

[Ben-Tal, Nemirovski and Roos](https://doi.org/10.1137/S1052623401392354), Conjecture A.5, p. 554, proposed $1/4$ for the closed nonpositive event. [Yuan](https://doi.org/10.1007/s40305-012-0001-8), §2, p. 156, (2.1)–(2.2), disproved it with the negative all-ones matrix on six signs, obtaining $14/64$. The four-sign witness above is an elementary adaptation of this rank-one example to the strict event. Counting the switched patterns also gives the sufficient direction of the equality test.

[Correia](https://doi.org/10.5281/zenodo.25262578), v1.0, Remark 1.1, records the conjectured sharp strict bound $1/8$ in every size. Theorem 2(i), Table 1, gives that minimum for four through eight signs. Theorem 2(iii) classifies equality for hollow matrices of rank two. Its product of two equal-magnitude two-term sums on disjoint supports appears above with one coefficient zero and the other two equal, up to switches and scaling. The strict results here cover every size and characterize equality without a rank restriction.

For the subsequent closed constant question, [Eriksson](https://github.com/lluiseriksson/vector-tomaszewski-rademacher-chaos/blob/07c3a5423ad84ae453ae7fd15676e8f5147b88fb/paper.tex), Theorem 1.2, gives the exact minima through six signs. Correia’s Table 1 and [Cao and Xiao](https://doi.org/10.5281/zenodo.25628549), v1.1, Theorem 1, give $3/16$ for five through eight signs. Padding by zeros and negating the matrix therefore give the closed bound here through eight signs. Cao and Xiao’s Theorem 2 gives $3/40$ as a lower bound for the unrestricted infimum. Their §4 also gives strict probabilities above $3/40$ for nonconstant centered polynomials of degree at most two. The weighted cosine estimate here adapts §4.2 and draws on earlier project work on small sets of signs. Priority is undetermined.

Eriksson’s [Lean companion](https://github.com/lluiseriksson/vector-tomaszewski-rademacher-chaos/blob/07c3a5423ad84ae453ae7fd15676e8f5147b88fb/VectorTomaszewski.lean) includes finite parity identities and a five-sign count. We inspected its statements without replaying the proofs. This package uses no code from it.

## Lean statements

[Challenge.lean](Challenge.lean) defines the events by counting Boolean assignments with false mapped to $-1$. [Solution.lean](Solution.lean) proves all four targets in namespace `QuadraticSigns`.

| Declaration | Result |
|---|---|
| `strictSigns` | Both strict inequalities in the event, with weak probability bounds |
| `equalitySigns` | Both directions of the equality test for each sign |
| `sharp` | A symmetric four-dimensional witness and the reversed sign for its negative |
| `closedSigns` | Both weak inequalities in the event, with strict probability bounds |

The [companion proof](informal-proof.md) explains the analytic estimates, equality argument and finite certificates.

## Provenance and license

The [repository root](https://github.com/wispiANt/lean-proofs) supplies the Apache-2.0 license. No dependency sources are distributed in this folder.

| Files | Origin and changes |
|---|---|
| Challenge.lean, Solution.lean, SignBounds.lean and SignBounds/*.lean | Project-authored Lean development. The statement definitions are repeated verbatim to keep the challenge independent. Four internal theorem names end in Core. The solution exposes the specified names. |
| Certificate, LinearPolynomial, LinearNear, LinearRight, FarTerms, FarBox, FarTree, TailRows and TailTree in SignBounds | Project-generated exact polynomial identities and integer witnesses. Lean proves their mathematical meaning and checks coverage. Replaying the Lean sources requires no generator. |
| Lake files, lean-toolchain and comparator.json | Layout adapted from [perfect-matching-diameter](https://github.com/wispiANt/lean-proofs/tree/7cb22d4e19f3dd7fcb8d4b85130465ec32a0ea66/perfect-matching-diameter), Apache-2.0. Project, modules and targets changed. The dependency versions match that revision. |
| Imports | [Lean 4.36.0](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), Apache-2.0, used without source changes. |

## Verify

Use `leanprover/lean4:v4.36.0` and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Start in this folder and check the standalone Challenge before the full build.

```sh
lake exe cache get
../scripts/check-challenge.sh .
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs), with the Python dependencies from the CI workflow installed, run

```sh
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py quadratic-signs
scripts/verify-comparator.sh quadratic-signs
```

Only the four target stubs in Challenge use `sorry`. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development. No human mathematical review is claimed.
