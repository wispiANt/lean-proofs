# Zhang’s row-norm conjecture and the exact criterion

Teng Zhang conjectures in [Conjecture 1.13, p. 8](https://arxiv.org/pdf/2603.07423v2#page=8) of *Plank Theorems, Gaussian Probabilistic Estimates and Rump’s 100 Euro Conjecture* that the following two bounds suffice. Let $A$ be a real $n$ by $n$ matrix with $n\ge 2$ and rows $r_i$. Assume

$$
\|r_i\|_2\ge 1 \quad (1\le i\le n),\qquad
\sum_i\frac{1}{1+\|r_i\|_2^2}\le 1.
$$

**The conjecture is true.** Some nonzero real vector $x$ satisfies $|(Ax)_i|\ge |x_i|$ for every $i$. The vector may have zero coordinates. At the uniform bound $\|r_i\|_2\ge\sqrt{n-1}$, each summand is at most $1/n$, recovering Bünger’s conjecture.

## Results

[Challenge.lean](Challenge.lean) gives the statements and [Solution.lean](Solution.lean) proves them.

* `Zhang113.conjecture_norm` uses the Euclidean norms as printed. `Zhang113.conjecture` gives the same result with $R_i=\sum_j A_{ij}^2$ in place of squared norms.
* **Extension.** Fix any positive list $R_1,\ldots,R_n$ with $n\ge2$. Then **every** real square matrix with those squared row lengths has such a vector if and only if $R_i\ge1$ for all $i$ and $\sum_i 1/(1+R_i)\le1$. This is `Zhang113.criterion`. Failure of a bound gives at least one counterexample with the prescribed lengths. Other matrices with those lengths may still have witnesses.

The [proof](informal-proof.md) adapts [our argument for Bünger’s conjecture](https://github.com/wispiANt/lean-proofs/blob/1ada99238495910191b7423bcb0954b878486483/bunger-row-norm/informal-proof.md). Different row lengths require different weights in the balancing step. A scaled staircase matrix supplies counterexamples when the reciprocal sum exceeds one. Priority is unknown.

## Prior results

Zhang proves the real case $n=2$ (Theorem 9.2), the complex analogue (Theorem 1.10) and a real result with an arctangent bound (Theorem 1.11) in the same paper. [Siegfried M. Rump](https://www.tuhh.de/ti3/rump/100EuroProblem.pdf) reports that Florian Bünger’s uniform conjecture was solved on August 6, 2026 (p. 1, Conjecture 2). The notice gives no proof or author for that solution.

Our earlier formalization of the uniform case, `Bunger.conjecture_two` (PALOMAR-2026-12-20-000084), requires $R_i\ge n-1$. For $n=3$, the list $(1,3,3)$ has reciprocal sum $1/2+1/4+1/4=1$ and falls outside that bound. The separate theorem `Bunger.strict_failure` classifies failure of strict expansion at the uniform bound for $n\ge3$. Here we require only weak inequalities.

## Provenance

The [Bünger package](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483/bunger-row-norm) and [The-Anh Vu-Le’s fixed-point library](https://github.com/vltanh/lean4-fixed-point/tree/5f650f00b1db63837a452696331a98ca886b94a8) both use Apache-2.0. We retain the [license](LICENSE) and Vu-Le’s file headers.

| Files | Origin and changes |
|---|---|
| `FixedPoint/Brouwer/{Ball,Convex,DetPolynomial,SmoothFixedPoint,SmoothRetraction}.lean`, `FixedPoint/Common/{ContinuousMap,Euclidean,NearestPoint}.lean` | Same paths in Vu-Le’s library via the Bünger package, unchanged. Includes `Brouwer.exists_fixedPoint`. |
| `Zhang113/{Alternative,Equilibrium}.lean` | Bünger’s `Bunger/` modules of the same names with namespace and credit comments changed. |
| `Zhang113/Balance.lean` | Adds weights to `Bunger/Balance.lean` and updates imports and namespace. |
| `Zhang113/Converse.lean` | Uses the staircase definition from `Bunger/Tournament.lean` and extends `staircase_obstruction` from `Bunger/Rigidity.lean` to vectors with zero coordinates. The two constructions are specific to this proof. |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `LICENSE` | From the Bünger package with project and library names updated. |
| Other files | Written for this result, including the column identities and scalar estimate. |

In the proof summary in `FixedPoint/Brouwer/SmoothRetraction.lean` (lines 25–27), the polynomial is the integral over the ball of the signed Jacobian determinant. It equals the image volume for sufficiently small positive parameters.

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

Claude Opus (version 5.6) and GPT-6.3 Astra independently reviewed the Lean formalization.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. Opus reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Astra reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Only comments changed in the Lean files. In `Column.lean` and `Estimate.lean`, the corrections identify the relevant proof sections, specify which off-diagonal terms cancel and state the positivity hypotheses. The statements, proofs and build inputs stayed the same. Reviewers followed instructions to keep their work separate. Development checks were separate. No human review is claimed.

## Verify

Use Lean 4.35.0-rc2 and Mathlib at `065356127b1dc0016f66b7283ce0ce2c4055aa55`. From the [repository root](https://github.com/wispiANt/lean-proofs), with the CI prerequisites including bubblewrap and PyYAML, run

```sh
(cd zhang-row-norm && lake exe cache get)
scripts/check-challenge.sh zhang-row-norm
(cd zhang-row-norm && lake build)
python3 -I scripts/axiom-probe.py zhang-row-norm
scripts/verify-comparator.sh zhang-row-norm
```
