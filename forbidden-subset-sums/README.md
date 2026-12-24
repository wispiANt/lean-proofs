# The quarter-limit for forbidden subset sums

Let \(F(M,n)\) be the largest size of a set \(A \subseteq \{1,\ldots,M\}\) with no nonempty subset summing to \(n\). Then

\[
\lim_{\substack{n\to\infty\\ n\equiv 6\pmod{12}}}
\frac{F(\lfloor 2n/3\rfloor,n)}{n}=\frac14.
\]

This is a formalization of a known proof, not a new mathematical result. It formalizes the [Zenodo follow-up](https://doi.org/10.5281/zenodo.24368074) to Mateo Matijasevick’s [Problem 9.1](https://arxiv.org/abs/2611.17205). The follow-up’s Lean supplement proved the limit conditional on Lev’s sumset-growth bound. Here that bound is proved using finite Kneser, following DeVos, and the limit is a single Lean theorem with no hypotheses. Guillabert and Camelo independently published an unconditional Lean proof of the matching upper and lower bounds, with Lev's Theorem 1 formalized, on 7 December 2026 ([max-otc/crx-erdos-361](https://github.com/max-otc/crx-erdos-361)); there the limit itself is stated in prose. Kneser's theorem was formalized in Lean earlier by Bakšys and Dillies; this package does not use that code. See the [informal proof](informal-proof.md) for the argument and its correspondence to the Lean files.

- [`Challenge.lean`](Challenge.lean) defines the extremal function independently and states `EStarQuarterLimit.quarter_limit_filter`. Only this statement template has a proof placeholder.
- [`Solution.lean`](Solution.lean) proves the same statement without importing the challenge. The supporting proofs are in [`QuarterLimit/`](QuarterLimit/).
- [`NOTICE`](NOTICE) records the reused sources, copyright notices, and licenses.

The project pins Lean 4.35.0-rc2 and Mathlib in `lake-manifest.json`. Run `lake exe cache get` and `lake build` from this folder to build the solution and its library. The theorem’s axiom audit is in `Solution.lean`.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

AI review covered the Lean statement and the Lev and Kneser steps.

No human mathematical review is claimed.

The mathematical result and reduction are credited to the follow-up’s authors; see [`formalization.yaml`](formalization.yaml).

[Repository root](../)
