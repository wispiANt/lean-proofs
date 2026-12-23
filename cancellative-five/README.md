# Cancellative five-uniform hypergraphs

A family of five-element sets is cancellative if A ∪ B = A ∪ C forces B = C. [Bollobás (1974), p. 24](https://doi.org/10.1016/0012-365X(74)90105-8) conjectured that for every rank the complete balanced multipartite family is largest; he proved rank three. For rank five, with ex₅(n) the maximum size of a cancellative family of five-sets on n vertices and P(n) = ∏_{j=0}^{4} ⌊(n+j)/5⌋:

* **CancellativeFive.sharp**: 3125·ex₅(n) ≤ n⁵ for every n.
* **CancellativeFive.multiples**: ex₅(n) = P(n) when 5 divides n.
* **CancellativeFive.eventual**: ex₅(n) = P(n) for all sufficiently large n. No explicit threshold is given.
* **CancellativeFive.density**: ex₅(n)/C(n,5) tends to 120/3125.

The bound for all n follows from the proposed product bound by AM–GM. At n = 8 it permits 10 edges, while P(8) = 8. The results leave the exact maximum for arbitrary n and the classification of extremisers unresolved. The [statement](Challenge.lean) contains the definitions and four deliberate placeholders. The [proof](Solution.lean) imports the proof library. See the [proof outline](informal-proof.md) and the [metadata](formalization.yaml).

## Mathematical context

[Füredi, §11, pp. 15–16](https://arxiv.org/pdf/1103.1934v1#page=15) credits Sidorenko with rank four. [Shearer, pp. 2–3](https://doi.org/10.37236/1239) gives a finite counterexample at rank ten. The rank-eleven example even exceeds the real bound (n/11)¹¹. [Liu, Shangguan and Zhang, p. 16](https://arxiv.org/pdf/2411.07908v1#page=16) record that the density was unknown for every rank at least five. For 5 ≤ n ≤ 10 they credit the product maximum to Frankl and Füredi (p. 2). Fixing an edge A gives an injection B ↦ B ∖ A and hence at most 2^(n−5) edges, exactly P(n) in this range. [Liu and Mubayi, Theorem 4.4](https://arxiv.org/pdf/1911.02090v2) bound the edge count by (s/5)^(5/4), where s counts the four-sets contained in some edge. Getting n⁵/3125 directly from this estimate requires s ≤ 5(n/5)⁴.

The proof here bounds the edge polynomial on the simplex by a support reduction, moment tables and a light-vertex charging argument, then passes to integer weightings and a compactness bound for eventual exactness.

## Related Lean results

PaperLib proves the [balanced bound in rank three](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/ExtremalGraphTheory/CancellativeTuran.lean). Its [cancellative pairs](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/SetFamily/CancellativePairs.lean) give the cancellation condition when the two families coincide. Its [forbidden configuration](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Hypergraph/PositiveCodegree/Families.lean) tests pairs of edges differing by one vertex. Here cancellation applies to every pair of distinct five-edges.

## Code provenance

| Files | Source and license | Use |
| --- | --- | --- |
| Mathlib | [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), Apache-2.0 | Unchanged pinned dependency. |
| All Lean files in this folder | Project code, Apache-2.0 | Definitions, proofs and certificates. |
| Bridge, Cost, Light, Bounds, Midpoint, LightReal, CostTree | Project code | Finite rational certificates written directly in Lean and checked by `decide +kernel`. Separate lemmas prove that each passing check gives the real inequality on its box. No generated files or native evaluation. |

## Verify

Use Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 as pinned. From this directory run `lake exe cache get` and `lake build`. From the [repository root](https://github.com/wispiANt/lean-proofs) with Python 3, PyYAML, Ruby and bubblewrap installed, run the checks below. The comparator uses Lean and the bundled independent kernels.

```sh
FOLDER=cancellative-five
ruby scripts/validate-formalization.rb "$FOLDER/formalization.yaml"
python3 -I scripts/check-lean-sources.py
(cd "$FOLDER" && lake exe cache get) && scripts/check-challenge.sh "$FOLDER"
(cd "$FOLDER" && lake build)
python3 -I scripts/axiom-probe.py "$FOLDER"
scripts/verify-comparator.sh "$FOLDER"
```

## Contributions and review

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification. Opus contributed Lean proofs, integrated the development and ported the package using Claude Code. Astra reviewed the literature and related formalizations and edited the package.

The Lean formalization was independently reviewed by Claude Opus 5.5 and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. Opus reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Astra reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. The changes to Lean files corrected comments, including proof references and descriptions of support and link weights. The statements, proofs and build configuration stayed the same.

Both reviews covered the original package and identified documentation issues. No human review is claimed.
