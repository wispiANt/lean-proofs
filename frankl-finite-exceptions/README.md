# Frankl's uniform intersection conjecture for all but finitely many pairs

Fix integers r ≥ 3 and t ≥ 1. Take k-subsets of an n-element set, with t ≤ k ≤ (r−1)n/r. Require that every choice of r members, allowing repetitions, has at least t common points.

Choose a block M of t + ri points and take every k-set missing at most i points of M. Maximize the size of this family over nonnegative integers i with t + ri ≤ n.

[Frankl.finite_exceptions](Solution.lean) proves that **outside a finite set of pairs (r,t)** this maximum is the answer simultaneously for every admissible n and k. Every largest family arises this way, allowing any block and any maximizing index. The theorem leaves finitely many pairs open. It gives no list or numerical bound, and the exceptional set could be empty. It gives no test for a specified pair.

Peter Frankl posed the maximum problem. We use [Yulai Ma, arXiv:2612.29659v1, p. 2](https://arxiv.org/pdf/2612.29659v1#page=2), the paragraph before Theorem 1.2. The equality classification strengthens that question within the scope above. Ma proves the range 2k ≤ n + t + r − 3 and the full star result for r ≥ 180t. The proof uses his shifting and uniform results and adapts his methods for the star range. See the [proof outline](informal-proof.md) and [mathematical credits](Challenge.lean). Frankl and Wang, [Conjecture 1.2 (1.2)](https://arxiv.org/pdf/2409.19344v1#page=2), cite Frankl’s 1977 thesis. We follow Ma’s index convention, since a nonempty model requires t+(r−1)i ≤ k. [Kupavskii and Shubin, Theorem 1.1(ii)](https://arxiv.org/pdf/2612.36093v1) independently obtain the same middle range as Ma. The chord argument draws on [Ling’s two-point reduction, Proposition 2.3](https://arxiv.org/pdf/2608.18392v2).

The related [near-half formalization](../tokushige-near-half/) treats each fixed pair for large n in a neighborhood of k/n = 1/2. Here the conclusion covers the whole admissible interval and every n outside the unidentified exceptional pairs. In the complementary formulation every r omitted sets, each of size d = n−k, have union of size at most n−t. This overlaps [Frankl and Kupavskii, Conjecture 2](https://arxiv.org/pdf/1901.09278v4#page=2) for d ≥ 2 and n ≤ rd. See also [Guo, Lu and Zhang, Corollary 1.5](https://arxiv.org/pdf/2612.32984v2#page=2) for d = 3. Priority of the finite-exceptions result is undetermined.

Two special cases follow directly from earlier [PaperLib results](https://github.com/google-deepmind/formal-papers/tree/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/SetFamily). For t = 1 the complements have size d = n−k with n ≤ rd and no r cover the ground set. Frankl’s union theorem gives the sharp bound and equality, as stated in [Cambie, Kim, Liu and Tran, Theorem 2.1](https://arxiv.org/pdf/2202.10365v2). Also, repeating choices gives pairwise t-intersection. Wilson’s bound therefore gives the star value for n ≥ (t+1)(k−t+1), with star rigidity under strict inequality. The metadata links the formal statements. These comparisons are based on source inspection. An independent statement by @cenyejinxi formulates the all-pairs size bound with a proof placeholder. It supplies no code or proof here.

## Verify

Lean 4.37.1 and Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf are pinned. From the [repository root](https://github.com/wispiANt/lean-proofs), run

```sh
(cd frankl-finite-exceptions && lake exe cache get)
scripts/check-challenge.sh frankl-finite-exceptions
(cd frankl-finite-exceptions && lake build)
python3 -I scripts/axiom-probe.py frankl-finite-exceptions
scripts/verify-comparator.sh frankl-finite-exceptions
```

Challenge contains one intentional placeholder. Solution proves the same statement independently of Challenge, using only propext, Classical.choice and Quot.sound.

## Code provenance

Unless a publication is named, section and theorem numbers in the Lean comments refer to working notes outside the package. The proof is self-contained apart from the pinned dependencies.

| Paths | Origin and changes |
|---|---|
| FixedProof/Many/{Defs,Shift,Prefix,Union,Bias,Weight,Sections,Caps,Single}.lean | Adapted from [erdos-frankl-cross/EF](https://github.com/wispiANt/lean-proofs/tree/e399de45aabba1cc9b60b85ad78aae737f24bf19/erdos-frankl-cross/EF), Apache-2.0. Defs uses Challenge primitives, Shift uses Shift and Compression. Local imports, reduced scope and changed bias interfaces. |
| FixedProof/Last/Prefix.lean, FixedProof/Ma/Shift.lean, StarProof/LargeK and Joined/LargeK shifting and prefix files | The same EF shifting and prefix arguments through earlier project adaptations, specialized to local family definitions and namespaces. |
| Remaining proofs and assembly | Project work under [Apache-2.0](../LICENSE). FixedProof/Corner/CalcAlg.lean contains generated polynomial calculations proved in Lean. Chord proves its range estimates by inequalities on intervals. No generator is needed to check the proof. |

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
