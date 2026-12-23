# The sharp leading factor for covering directed cycles

How much more can it cost to hit every directed cycle of length $k$ than to fractionally pack those cycles? Let $C_k$ be the least factor for finite simple unweighted digraphs, allowing opposite arcs. We prove

$$C_k/k \longrightarrow c_*, \qquad 0.539 < c_* \le 0.545.$$

The upper bound $\tau_k \le c_* k\,\nu_k^*$ holds for every $k\ge2$ even in finite directed multigraphs with nonnegative real arc weights. For each real $c<c_*$ and **every sufficiently large** $k$, some simple unit-weight digraph without opposite arcs satisfies $\tau_k>ck\,\nu_k^*$. The value of $c_*$ is specified by a probability problem below. The limit does not determine the individual factors.

Raphael Yuster asks on [p. 3 of arXiv:2312.01901v1](https://arxiv.org/pdf/2312.01901v1#page=3), after Corollary 1.4, whether the constants in Theorem 1.2 and its corollaries can be improved. For the fractional packing comparison in Theorem 1.2, $0.545k$ improves $2k/3$ and gives $2.725$ in place of $25/8$ at $k=5$. The formalized comparisons use fractional packing. Conjecture 1.5 concerns the integral packing number $\nu_k$, which satisfies $\nu_k\le\nu_k^*$ for unit weights. The Lean targets do not include that conjecture or a polynomial-time algorithm.

## Statements

A cycle visits $k$ distinct vertices in cyclic order. Each parallel arc is a separate choice. A cover meets every such cycle and $\tau_k$ is its minimum weight. A fractional packing assigns nonnegative mass to each cycle, with the total through an arc bounded by its weight. Its maximum total mass is $\nu_k^*$. Rotations describe the same arc set.

Choose a probability law on $[0,1)$ at random, then draw $X,Y$ independently from that same law. The constant $c_*$ is the infimum of $c$ for which one such experiment satisfies $\Pr(Y-X\le e)\le c(1+e)$ simultaneously for all real $e\ge-1$. [Challenge.lean](Challenge.lean) represents the random law by a Markov kernel. No optimizer for this game is assumed.

All ten results in [Solution.lean](Solution.lean) belong to `YusterSharp`.

| Declaration | Conclusion |
|---|---|
| `bestFactor_limit`, `bestFactor_le_cStar` | The limit above and $C_k\le c_* k$ for $k\ge2$. |
| `lower_bound` | The oriented witnesses above, with the threshold depending on $c$. |
| `cStar_bounds` | The strict lower and weak upper bounds above. |
| `upper_bound`, `upper_bound_545`, `upper_bound_sqrt` | The weighted inequality for $k\ge2$ with multipliers $c_*k$, $0.545k$ and $(2-\sqrt2)k$. |
| `upper_bound_three` | The triangle multiplier is at most $1.635$. |
| `cover_of_fracCover` | For $k\ge2$, nonnegative arc values summing to at least one around each cycle give a cover costing at most $c_*k$ times their weighted sum. |
| `optima_attained` | Both graph optima are attained for $k\ge2$, including when there are no cycles. |

## Prior bounds and related formalizations

For triangles, [Cooper, Grzesik, Kabela and Král’, Theorem 2](https://arxiv.org/pdf/1909.07120v2) give the weighted factor $1.8$. Our [earlier triangle proof](https://github.com/wispiANt/lean-proofs/blob/d528da50cd9586f5bbd768ee8fcb38b7fe8088fd/weighted-directed-triangle-cover/Solution.lean) proves attainment and a factor of $7/4$ for loopless multigraphs. At $k=3$, the results here recover attainment and give $1.635$ on that domain.

In the hypergraph with arcs as vertices and cycle copies as edges, PaperLib’s fractional matching theorem gives packing attainment for unit capacities. Tau Ceti’s general frequency bound gives a factor of $k$ since each cycle has $k$ arcs. The improvement here uses cyclic order. A separate result by LeanAportes bounds the fractional packing of shortest cycles under a girth hypothesis. See [formalization.yaml](formalization.yaml) for the exact declarations and revisions.

## Method and credit

[Kalantarzadeh, Klein and Reis](https://arxiv.org/abs/2507.07943v1), *A Randomized Rounding Approach for DAG Edge Deletion*, §2, Lemmas 2.1–2.2 and Theorems 2.4–2.5, give the random vertex label rule for deleting paths in acyclic digraphs. Their uniform and tuned laws give factors $(2-\sqrt2)(k+1)$ and $0.549(k+1)$. Section 3 proves $\alpha>0.539$ by Fourier analysis and reports a stronger $0.542$ bound for the single-law game. The [proof here](informal-proof.md) adapts the threshold and Fourier arguments. Telescoping around a cycle replaces $k+1$ by $k$. Uniform labels already give $(2-\sqrt2)k$ by the same distribution calculation. In Lean, `upper_bound_sqrt` follows from the stronger numerical bound. A mixture gives the upper certificate, and finite-field graphs turn an obstruction for mixtures into actual lower examples. Priority is unknown.

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

Claude Opus (version 5.6) and GPT-6.3 Astra independently reviewed the Lean formalization.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. Opus reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Astra reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Only comments changed in the Lean files. They clarify the alphabet size and threshold for patterns, the rounding inequality and the notation in the mixing bound. The statements, proofs and build inputs stayed the same. Development checks were separate. No human review is claimed.

## Provenance

All listed code is Apache-2.0. See [LICENSE](LICENSE) and the retained upstream [NOTICE](NOTICE).

| Files | Origin and changes |
|---|---|
| `YS/Vendor/Farkas.lean`, `YS/Vendor/FourierMotzkin.lean` | Samuel Schlesinger, [cslib-frontier at 3edaa3e](https://github.com/cslib-community/cslib-frontier/tree/3edaa3ebf95cb6efbcf06b44c874b0aa74d90b6c/CslibFrontier/Foundations/LinearAlgebra/Matrix), via [Loom/Vendor at 1ada992](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483/loomplanes/Loom/Vendor). Local import and omission of the project initialization import. |
| `YS/Duality.lean` | Adapts [Loom.duality at 1ada992](https://github.com/wispiANt/lean-proofs/blob/1ada99238495910191b7423bcb0954b878486483/loomplanes/Loom/Duality.lean) to cycle incidence and arbitrary capacities. |
| `YS/Mixing.lean`, `YS/Field.lean`, `YS/Host.lean`, `YS/Cover.lean`, parts of `YS/Pattern.lean` | Adapted from our variable-length construction. Its mixing proof and parts of the field proof generalize [YC4/Mixing.lean and YC4/Field.lean at 1ada992](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483/yuster-directed-c4/YC4), including `mixing`, `bCard` and `indep`. The characteristic, dimension, number of generator types and word threshold now vary. |
| Remaining files | Project definitions, proofs, interfaces and Lake configuration. `YS/CertData.lean` provides a direct witness. Its integer tables are verified in Lean from the listed masses. |

## Verify

Lean and Mathlib v4.35.0-rc2, Mathlib commit [0653561](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55). From the [repository root](https://github.com/wispiANt/lean-proofs), with the CI dependencies including bubblewrap installed, run

```sh
FOLDER=directed-cycle-cover-factor
ruby scripts/validate-formalization.rb "$FOLDER/formalization.yaml"
python3 -I scripts/check-lean-sources.py
(cd "$FOLDER" && lake exe cache get)
scripts/check-challenge.sh "$FOLDER"
(cd "$FOLDER" && lake build)
python3 -I scripts/axiom-probe.py "$FOLDER"
scripts/verify-comparator.sh "$FOLDER"
```

The placeholders in Challenge are deliberate. The solution and library contain none.
