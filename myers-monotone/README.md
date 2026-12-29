# The minimum number of monotone subsequences

How few increasing or decreasing subsequences of a given length can a permutation have?
For positive integers $k,n$, write $n=kq+r$ with $0\le r<k$. The minimum for
length $k+1$ is

$$
(k-r)\binom q{k+1}+r\binom{q+1}{k+1}.
$$

For instance, at $n=5$, $k=2$, the permutation $1,0,4,3,2$ has just one
monotone triple. The theorem says that every permutation of five elements
has at least one.

[Myers.myers](Solution.lean) proves the lower bound and supplies an attaining
permutation for every positive pair. It does not classify the minimizers.
[Definitions](Myers/Definitions.lean) counts subsets of positions of the
required size, with the order inherited from the positions. The entries on
those positions must be strictly increasing or strictly decreasing.

## Sources and proof

Mike Atkinson, Michael Albert and Derek Holton posed the counting problem,
as Joseph Samuel Myers records on p. 2. Myers proposed the formula in [Conjecture 2](https://doi.org/10.37236/1676)
in *The minimum number of monotone subsequences*, Electronic Journal of
Combinatorics 9(2), R4 (2002), p. 3. His construction on p. 2 gives
attainment. He also proved the triple case. Repeated deletion using the
[Erdős–Szekeres theorem](https://www.numdam.org/item/CM_1935__2__463_0/)
gives the exact bound through $n=k^2+k$. Earlier results include the
range near $k^2$ for large $k$ in [Samotij and Sudakov, Theorem 1.3](https://arxiv.org/abs/1405.6894v1)
and the length-four result for sufficiently large orders in
[Balogh et al., Theorem 4](https://arxiv.org/abs/1411.3024v1).
The same six authors obtained exact results for lengths five and six
for sufficiently large orders. See [Jan Volec’s thesis](https://doi.org/10.82444/warw.33696946),
p. iv and Theorems 3.21 and 3.24. For layered permutations,
[Bastos and Coregliano, Theorem 1.9](https://arxiv.org/abs/1510.07312v3)
give the limiting density for $k\ge2$. We make no claim of priority for the unrestricted result.

The [proof guide](informal-proof.md) follows the Lean argument. The main
steps are the [supporting lines](Myers/Supporting.lean), the
[length-four proof](Myers/ThreeFinal.lean), the [two induction steps](Myers/Induction.lean)
and the [combination of the exceptional and general cases](Myers/FinalReduction.lean).
All finite certificates are present as Lean source. No generator is needed to build.

## Related Lean results

[PermErdosSzekeres.erdos_szekeres_av_zero](https://github.com/yooeonwoo/perm-erdos-szekeres-lean/blob/9b94defe1efa02d095aab84a3fa24541a597ceef/PermErdosSzekeres/Rank.lean)
(PALOMAR-2026-11-29-000105) counts permutations avoiding both patterns.
Above $k^2$ there are no such permutations. Deleting one point from a
monotone witness at each step therefore gives at least $n-k^2$ distinct
witnesses when $n>k^2$. [PaperLib](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Order/Monotone/ErdosSzekeres.lean)
also gives the equal-block example at $k^2$.

For $k=2$ and $n=2m$, join two positions when their values increase
in position order. Triangles in this graph and its complement count
the increasing and decreasing triples respectively. Thus
[LeanPool’s even-order Goodman bound](https://github.com/LeanPool/lean-pool/blob/a879220b5004d95aebe041948b493dca9e623472/LeanPool/GoodmanSupersaturation/Goodman.lean)
gives the sharp lower bound $n(n-2)(n-4)/24=2\binom m3$.
These deductions explain the overlap. The proof here uses its own
rank sums for triples. See [the metadata](formalization.yaml) for
the related declarations. We inspected their source without replaying
their proofs.

## Verify

Use Lean 4.37.1 with Mathlib at
[58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).
From the [repository root](https://github.com/wispiANt/lean-proofs) on Linux,
with Elan, Python, PyYAML and bubblewrap installed, run

```sh
cd myers-monotone
lake exe cache get
../scripts/check-challenge.sh .
lake build
cd ..
python3 -I scripts/axiom-probe.py myers-monotone
scripts/verify-comparator.sh myers-monotone
```

[Challenge.lean](Challenge.lean) is the standalone statement for Comparator.
Its single placeholder is intentional. The proof imports a separate copy
of the definitions and never imports Challenge. The permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`. Allow several hours for
the finite reductions and kernel checks.

## Provenance

| Material | Origin and use |
|---|---|
| Problem and construction | Myers, pp. 2–3. The construction uses opposite orders of the same balanced blocks. |
| Lean modules and certificate data | Developed for this proof by this project. The generators select candidate witnesses, tables and subdivisions. Lean verifies their conclusions and coverage. |
| Library | [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf), Apache-2.0, imported as a dependency. No external proof source was vendored. |

The package uses the [Apache License 2.0](LICENSE).

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon. AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

Python helped find finite witnesses. The resulting inequalities, coverage
proofs and inductions are expressed in Lean.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
