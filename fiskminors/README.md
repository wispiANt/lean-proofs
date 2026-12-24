# The sign of Fisk’s adjacent minors

Both determinants printed in [Steve Fisk, *Questions about determinants and polynomials*, v1](https://arxiv.org/pdf/0808.1850v1#page=3), Question 5 and Question 6 at d = 1, give **−1** on the stable pencil
\((1+2x)+y(1+x)\). All four coefficients are positive. The constant output has no roots and fails the positive coefficient requirement. The second matrix is the transpose of the first. Remark 5 gives the negative of the Turán difference in Question 1. Remark 6 specializes Question 6 to a pencil.

## Results

Use Definition 1 on page 1. Write \(f=\sum a_k x^k, g=\sum b_k x^k\), extending by zero. A good polynomial has positive coefficients from zero through its degree and only strictly negative roots. The pencil condition means \(f(x)+yg(x)\) never vanishes when both imaginary parts are positive. Roots may repeat. Positive constants qualify.

| Lean declaration | What it proves |
| --- | --- |
| `Fisk.question5` | The displayed pencil has good inputs and printed output −1. |
| `Fisk.question6` | The same example is stable with a full positive rectangle of coefficients and printed output −1 at d = 1. |
| `Fisk.corrected` | For good inputs satisfying the pencil condition, the printed polynomial equals −D, where \(D_k=a_{k+1}b_k-a_kb_{k+1}\). D vanishes exactly for scalar multiples. Otherwise D is good of degree \(\deg f-1\). |
| `Fisk.correctedSlice` | For a stable real bivariate polynomial with nonnegative coefficients take f and g as the constant and linear coefficients in y. The printed slice equals −D. D vanishes exactly when f is zero or g is a scalar multiple of f. Otherwise its degree is \(\deg f-1\), its coefficients are nonnegative and all roots are real and nonpositive. |
| `Fisk.weighted` | For each real weight sequence with \(\lambda_0=1\), preservation on nonproportional good pencils, preservation on good single inputs with difference weights and the all-degree binomial root test are equivalent. See [the formulas](informal-proof.md). |
| `Fisk.interlacing` | For each such normalized sequence satisfying the binomial tests, the pencil with first input \(U_\mu(f)\) and second input \(D_\lambda(f,g)\) is stable for every nonproportional good pencil. |

The first two rows refute the printed conclusions. The corrections reverse the sign and allow zero. The slice result permits arbitrary degree in y. For example, \(F=x(1+x+y)\) gives \(D=x\), so strict negativity of the roots would fail for sparse inputs. We consider only \(d=1\) in Question 6.

## Mathematical context

Fisk posed both questions in 2008. His earlier [*Polynomials, roots, and interlacing*, v2](https://arxiv.org/pdf/math/0612833v2) asks about contiguous minors up to sign in Question 103. Lemma 1.20 and Remark 1.21 describe deletion of linear factors, and Lemma 3.20 concerns minor signs. See also [*An introduction to upper half plane polynomials*, v1](https://arxiv.org/pdf/0711.4043v1), Facts 2 and 5–7, for the relation between consecutive slices.

The equivalence for single inputs and binomial tests is a known consequence of [Petter Brändén, *Iterated sequences and the geometry of zeros*, v3](https://arxiv.org/pdf/0909.1927v3#page=7), Theorem 4.2 (i)–(ii). We prove a normalized, strict variant in all degrees. The proof adapts his coefficient identity and polarization from §§2–3. To handle pairs, it places the contributions from all factor deletions in a common half-plane before summing. Individual real-rootedness alone would not justify this step.

## Verify

Use Lean `leanprover/lean4:v4.36.0` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In this folder run `lake exe cache get` and `lake build`. The six statement placeholders are confined to Challenge.lean. The solution permits only `propext`, `Classical.choice` and `Quot.sound`. From the [repository root](https://github.com/wispiANt/lean-proofs) run

```sh
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py fiskminors
scripts/verify-comparator.sh fiskminors
```

## Provenance

| Files | Origin and changes |
| --- | --- |
| PaperLib/Analysis/Interlacing/{Basic,Obreschkoff,Wagner}.lean | The Formal Papers Authors, [Formal Papers: A Shared Lean 4 Library and Formalized Paper Corpus](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Interlacing). Unchanged. Apache-2.0, see [PaperLib/LICENSE](PaperLib/LICENSE). Wagner supplies real splitting, coefficient signs and the linear-combination criterion. |
| lean-toolchain, lakefile.toml, lake-manifest.json, comparator.json | Same project layout as [perfect-matching-diameter](https://github.com/wispiANt/lean-proofs/tree/38d67714853f76063e81831c9ba1c70c79833a7e/perfect-matching-diameter), Apache-2.0. Package name, library list and comparison targets customized. |
| Challenge.lean, Solution.lean, FiskMinors.lean and FiskMinors/ | Written for these results. The solution shares the challenge definitions and gives independent proofs of the targets. Apache-2.0. |

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.
