# Three-wise intersection under regularity or symmetry

There is a real constant $c>0$ such that for every positive integer $n$ and every family $A$ of subsets of an $n$-point set,
$$
|A| \le 2^{n-c n^{1/21}}
$$
whenever every three members have a common point and either of the following holds.

* Every point occurs equally often and $A$ is closed under supersets.
* For every ordered pair of points a permutation preserving $A$ takes the first to the second.

The three members may coincide. The second hypothesis allows families that are not increasing. The empty family satisfies the bound. For nonempty families applying the increasing logarithm to base two gives the inequality asked for in both papers.

| Declaration in [Solution.lean](Solution.lean) | Question |
| --- | --- |
| `Threewise.regular_increasing` | [Keith Frankston, Jeff Kahn and Bhargav Narayanan, §4, p. 8](https://arxiv.org/pdf/1712.09711v1#page=8) |
| `Threewise.symmetric` | [David Ellis and Bhargav Narayanan, Conjecture 3.1, p. 5](https://arxiv.org/pdf/1608.03314v5#page=5), strengthened to give one constant for both classes |

Both questions ask for some universal positive exponent. Here it is $1/21$. The two declarations express the same estimate. Taking the upward closure of a symmetric family preserves three-wise intersection and symmetry. Transitivity then makes the closure regular, so the first bound applies and bounds the original family as well. Conversely, the second declaration includes the regular increasing case explicitly.

## Earlier bounds

Write $\alpha=|A|/2^n$. Frankston, Kahn and Narayanan prove $\alpha=o(1)$ for regular increasing families in Theorem 1.2. Ellis and Narayanan prove $\alpha\le n^{-c_0}$ for some $c_0>0$ under symmetry in Theorem 1.2. [Fan Chang, Theorem 1.1](https://arxiv.org/pdf/2608.20242v1#page=2) gives $\alpha\le\sqrt{W(n)/n}$ for regular increasing families, where $W$ is the Lambert W function. This also applies by upward closure. These bounds do not give the requested power of $n$ in the deficit $n-\log_2|A|$.

The [proof here](informal-proof.md) uses two successive restrictions and finite-field almost periodicity. It keeps all sections on the original cube. This lets the last convolution use a function dominated pointwise by the first restricted density.

## Related formalizations

The Wu–Feng formalization in Google DeepMind’s 2026 collection proves preservation of intersection under upward closure in `IsRWiseIntersecting.upset`. We prove this step directly for triples in [`inter_closure`](Threewise/Encode.lean). The Wu–Feng biased measure bound gives only $1/2$ at uniform measure, as does the cross-intersection product estimate for three identical families. The trureturing density and degree estimates concern the complementary covering formulation and give constant bounds after division by 2^n under their respective hypotheses. See [formalization.yaml](formalization.yaml) for revisions and declarations. None of these comparisons supplies code for this proof.

## Verify

Use Lean `leanprover/lean4:v4.36.0` with [mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In this directory run

```sh
lake exe cache get
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs) with this folder installed as `threewise`, run

```sh
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb threewise/formalization.yaml
python3 -I scripts/axiom-probe.py threewise
bash scripts/verify-comparator.sh threewise
```

Only the two statements in [Challenge.lean](Challenge.lean) have placeholders. Solution imports the library independently. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

| Paths | Source and changes |
| --- | --- |
| `Threewise.lean`, `Threewise/`, `Challenge.lean`, `Solution.lean` | Written for this proof. The definitions in `Threewise/Statement.lean` also appear inline in Challenge. |
| Lake files, comparator and metadata layout | [PalomarTemplate at 0b86903](https://github.com/PalomarRegistry/PalomarTemplate/tree/0b86903f2555fa132465c8a5c4d9f16d9051a2e0), Apache-2.0. Package names, declarations, content and dependency pins set for this project. |
| `PaperLib/` and [LICENSE](LICENSE) | [Google DeepMind formal-papers at 6fbdced](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819), Apache-2.0. Unmodified source files and upstream licence. |

The imported result is `AddChar.finiteFieldAlmostPeriodicity_pillar`. Its source credits Schoen and Sisask for the finite-field estimate. The following list gives the complete included source tree relative to `PaperLib/`.

* `Analysis/Fourier/FiniteAbelian.lean`
* `Analysis/Fourier/WienerNorm.lean`
* `Combinatorics/Additive/AlmostPeriodicity.lean`
* `Combinatorics/Additive/AlmostPeriodicity/BohrSubgroupLift.lean`
* `Combinatorics/Additive/AlmostPeriodicity/CrootSisaskShift.lean`
* `Combinatorics/Additive/AlmostPeriodicity/FourierApprox.lean`
* `Combinatorics/Additive/AlmostPeriodicity/SpectralChang.lean`
* `Combinatorics/Additive/Bohr.lean`
* `Combinatorics/Additive/BohrConvolution.lean`
* `Combinatorics/Additive/BohrDilationBound.lean`
* `Combinatorics/Additive/BourgainRegularBohr.lean`
* `Combinatorics/Additive/RegularBohr.lean`
* `Combinatorics/Additive/RegularBohr/Basic.lean`
* `Combinatorics/Additive/RegularBohr/MultiBohr.lean`

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.
