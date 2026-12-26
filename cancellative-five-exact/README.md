# Exact size and equality for cancellative five-uniform hypergraphs

A family of five-element subsets is **cancellative** if union with any one member is injective on the family. On an $n$-element ground set the largest possible size is

$$P(n)=\prod_{i=0}^4\left\lfloor\frac{n+i}{5}\right\rfloor.$$

**Equality holds exactly for all transversals of a balanced partition into five parts.** The part sizes differ by at most one. For example, on eight vertices they are $1,1,2,2,2$, giving eight edges. For $n<5$ there is an empty part and the only family is empty.

The single target [`CancellativeFive.exact_five`](Solution.lean) proves the maximum, the upper bound for every valid family and both directions of equality. [Challenge.lean](Challenge.lean) states the problem with one deliberate proof placeholder. Its `BalancedFamily` uses one bijection for the entire partition. See the [proof guide](informal-proof.md) and [metadata](formalization.yaml).

## Source and scope

[Béla Bollobás (1974), printed p. 24](https://doi.org/10.1016/0012-365X%2874%2990105-8) asks for the bound and equality characterization in general rank. His forbidden containment $B\triangle C\subseteq A$ for distinct $B,C$ is precisely failure of cancellation. This package treats rank five only.

**Priority is unknown.** After Theorem 1.2 on page 2 of their [1 December 2002 manuscript](https://homepages.math.uic.edu/~mubayi/papers/stabilityf.pdf#page=2), Peter Keevash and Dhruv Mubayi attribute the rank-five result, including uniqueness, to Kleitman and Sidorenko as unpublished. The corresponding paragraph on page 164 of the [journal article](https://doi.org/10.1016/j.jctb.2004.05.003) omits that attribution. Neither text gives the rank-five proof. We have no argument by Kleitman and Sidorenko to compare.

Our [earlier Lean package](https://github.com/wispiANt/lean-proofs/tree/52c464d724b3a280b8df9ef1b246b602466b0471/cancellative-five) proves the sharp leading bound, density, exact size at multiples of five and eventual exact size. Its library also constructs the balanced example at every order and proves the maximum through six vertices. These results leave some finite orders and the general equality classification unresolved. Only the all-order theorem including equality is submitted here.

For $5\le n\le10$ the size also follows from the result of Frankl and Füredi reported by [Liu, Shangguan and Zhang, p. 2](https://arxiv.org/pdf/2411.07908v1#page=2). This is indirect credit for the numerical bound. We could not check the original paper for equality cases.

The [related formalizations](formalization.yaml) include the rank-three theorem, the cancellation condition, bounds for pairs of families and an obstruction involving edges that differ by one vertex. For example, the upper bound in `TruthMines.Cancellative.Density.sandwich` gives 32 at ten vertices when both families coincide. We inspected these external statements without independently verifying their proof dependencies. We use no code from those projects.

## Code provenance

All project files use the [repository license](https://github.com/wispiANt/lean-proofs/blob/1ada99238495910191b7423bcb0954b878486483/LICENSE), Apache-2.0.

| Files | Origin and changes |
| --- | --- |
| `CancellativeFive/*.lean` listed below | [Earlier project library](https://github.com/wispiANt/lean-proofs/tree/52c464d724b3a280b8df9ef1b246b602466b0471/cancellative-five), Apache-2.0. Same basenames, moved into this directory with local imports qualified. |
| Remaining library, `Challenge.lean`, `Solution.lean` | Project definitions and proofs. The statement copies the relevant definitions from Foundation and ExactStatement. The solution combines the local estimates and the integer reduction. |
| `lakefile.toml`, `comparator.json` | Adapted the [project layout](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483/perfect-matching-diameter), Apache-2.0, changing the library and target names. |
| `lean-toolchain`, `lake-manifest.json` | Project dependency pins for Lean 4.36.0 and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), Apache-2.0. No vendored dependency code. |

Shared modules by basename are Analysis, Bounds, Bridge, Cauchy, Charge16, Close, Cost, CostReal, CostTree, Cover, Density, EqChar, Eventual, Expansion, Foundation, Gap, Hessian, Incidence, Incidence16, Light, Light16, LightReal, LightTriple, Links, Maclaurin, Midpoint, Moment, Near, Newton, Residual, Shadow, Sharp, Small, Stationary, Support, Tables, Triples, Variation and Weighted.

## Verify

Use Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 as pinned. From this directory run `lake exe cache get` and `lake build`. From the [repository root](https://github.com/wispiANt/lean-proofs) with Python 3, PyYAML, Ruby and bubblewrap installed, run the checks below. The comparator uses Lean and the bundled independent kernels.

```sh
FOLDER=cancellative-five-exact
ruby scripts/validate-formalization.rb "$FOLDER/formalization.yaml"
python3 -I scripts/check-lean-sources.py
(cd "$FOLDER" && lake exe cache get) && scripts/check-challenge.sh "$FOLDER"
(cd "$FOLDER" && lake build)
python3 -I scripts/axiom-probe.py "$FOLDER"
scripts/verify-comparator.sh "$FOLDER"
```

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean statements, definitions, main proof arguments, build configuration and standalone Challenge file. Review of the reused library included its statements and selected proof arguments. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
