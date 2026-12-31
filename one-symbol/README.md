# Growing-alphabet one-symbol comparison

[OneSymbol.comparison](Solution.lean) proves a quantitative version of the one-symbol construction for growing alphabets. It preserves the given group of site permutations, even when the action is intransitive. The comparison leaves the exact maximizers undetermined for both fixed and growing alphabets.

## Question

[Eberhard, Kahn, Narayanan and Spirkl, §4, p. 5](https://arxiv.org/pdf/1909.11578v4#page=5) ask whether every largest symmetric intersecting family of words over $k≥3$ letters is set-intersecting. Symmetry means that the group preserving the family acts transitively on the sites. A set-intersecting family consists of all words whose occurrences of one fixed letter contain a member of a symmetric intersecting family of site sets.

The [length-eight result](https://github.com/wispiANt/lean-proofs/blob/edc0fb5ae47b50fd1f8862c42c070c54777a46bc/ekns/Solution.lean) refutes this universal assertion for every $k≥3$. Here the question is how closely the construction can match the size of a largest family as the alphabet grows.

Fix positive $h,D_0$. There are constants $C,δ>0$ and an integer $k_0≥3$ such that whenever $k≥k_0$, $n>0$ and $|k^2\log(k)/n-h|≤δ$, the following holds.

Let $G$ be any permutation group on the sites. In a nonempty invariant family $F$ of length-$n$ words over $k$ letters, require each pair to agree somewhere. Write $N=n/k$ and $D=-\log(|F|/k^n)$. If $D≤D_0N$, there exists a nonempty increasing invariant family $B$ of pairwise intersecting subsets of sites satisfying

$$-\log P_{1/k}(B)≤D+C N\frac{\log\log k}{\log k}.$$

Here $P_p$ uses independent inclusion at rate $p$ and logarithms are natural. The occurrence set of a specified letter in a uniform word has exactly this product law at $p=1/k$. Requiring that set to belong to $B$ gives an intersecting word family. Both invariance conditions use the same action.

The proof takes $C=500(D_0+2)$ and $δ=h/2$. Consequently the additional loss is $o(N)$ along every sequence with $k$ tending to infinity and $k^2\log(k)/n$ tending to $h$. In particular, take a largest symmetric intersecting family satisfying the displayed loss hypothesis and use its transitive group. The resulting one-letter family has size at least $|F|\exp(-o(N))$. This compares sizes on the logarithmic scale. The allowed multiplicative gap can grow without bound.

## Proof

The [informal proof](informal-proof.md) follows the Lean argument. A square-zero ideal converts words to weighted records. Two spread extractions give sets with controlled loss, and a coefficient chosen after seeing the other record rules out disjoint translates. The probabilistic input is [Mossel, Niles-Weed, Sun and Zadik, Theorem 1.2](https://arxiv.org/pdf/2209.11347v2#page=2). Priority is unknown.

The proof uses the labelled blocks in `Blocks.lean` for the dimension bound. `Matrix.lean` and the abstract dimension bound in `Dimension.lean` give an auxiliary approach. Related formalizations of spread bounds include [facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean/blob/97ec02d03393309886ba140f7e76d8f2a7438b6f/library/MathlibExt/Combinatorics/SetFamily/SpreadLemma.lean), [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers/blob/f46b1d70369c9e78cf9f779fffcbb993c8c8dfae/PaperLib/Combinatorics/SetFamily/SpreadLemma.lean), [cslib-community/cslib-frontier](https://github.com/cslib-community/cslib-frontier/blob/c123fffb731672c8aadd5b431cae4a5a612ee344/CslibFrontier/Foundations/Combinatorics/SetFamily/SpreadLemmaAndSunflowerBound.lean). The adapted code comes from Patel.

## Provenance

| Files | Source and changes |
|---|---|
| OneSymbol/Spread.lean | [Neal Patel, SpreadLemma.lean](https://github.com/thatnealpatel/proofs/blob/523bc69e76a9b500ea3fc45731b69bb0474a4dba/Proofs/Sorry/Erdos/Erdos20/SpreadLemma.lean), commit 523bc69e76a9b500ea3fc45731b69bb0474a4dba, MIT. See [LICENSE-Patel](LICENSE-Patel). Adapted §§1–5 from rational to real weights, changed imports and lemma names, omitted the uniform-weight and sunflower sections. |
| Other Lean files | Project arguments and formalization under the [repository root](https://github.com/wispiANt/lean-proofs) Apache-2.0 license. |
| Lake configuration | Lean v4.36.0 and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), Apache-2.0. No vendored Mathlib sources. |

## Verify

With Lean v4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 run

```sh
lake exe cache get
lake build
```

The independent [challenge](Challenge.lean) has one deliberate target placeholder. The solution imports only the proof library. From the repository root on Linux with Python, PyYAML, Ruby and Bubblewrap, run the following checks.

```sh
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb one-symbol/formalization.yaml
python3 -I scripts/axiom-probe.py one-symbol
scripts/verify-comparator.sh one-symbol
```

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the standalone Challenge, statements, definitions, proof argument and build configuration. Review of the adapted spread proof included its statements and selected proof bodies. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
