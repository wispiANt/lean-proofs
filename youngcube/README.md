# Mixed Young inequality on the binary cube

Which two input exponents give constant one at output two? For **each fixed integer d ≥ 1**, take independent real functions on ℤᵈ supported in {0,1}ᵈ. Use counting measure and ordinary addition, so two ones add to two. The answer is the same in every such dimension.

[Beltran, Ivanisvili, Madrid and Patil](https://arxiv.org/pdf/2507.06115v1#page=3) ask about (1.5) in Corollary 1.5 and Figure 1. Theorem 1.4 settles the critical line. [Crmarić, Kovač and Shiraki](https://arxiv.org/pdf/2507.01359v1#page=27) identify the same missing characterization in Remark 15 after (9.15). The one answer is [YoungCube.mixed_young](YoungCubeSolution.lean).

## Read the region

Start with 1 ≤ p,q ≤ ∞. Reject if either exceeds 2. Of the pairs left, accept if either is 1. Otherwise for each s in {p,q} put

* T(s) = 0 for s ≥ 4/3. For 1 < s < 4/3 take the unique positive t with sinh(st/2) = 2 sinh((1−s/2)t).
* D(s,t) = (2 cosh(st/2))^(2/s) and B(s) = (4 cosh T(s) + 2)/D(s,T(s)).

Accept exactly when **B(p) ≤ 2^(2/q) and B(q) ≤ 2^(2/p)**. This tests both yellow interiors in Figure 1. On its 1/p = 1/2 edge only q = 1 passes, and on 1/q = 1/2 only p = 1 passes.

Supporting results in `YoungCubeSolution` are `YoungCube.edges` and `YoungCube.sharp`. Extend B by B(1) = 2 and B(s) = 6/2^(2/s) for s > 2, with 1/∞ = 0. The least constant is the d-th power of the square root of max{1, B(p)/2^(2/q), B(q)/2^(2/p)}. See the [proof](informal-proof.md) and [statement](YoungCubeChallenge.lean). Other outputs and reverse bounds are outside scope.

## Provenance

| Files | Source and terms | Changes |
| --- | --- | --- |
| YoungCube/Tensor.lean | [YoungTensor.lean](https://github.com/VjekoKovac/lean-binary-fourier/blob/d7263e8cda4702b10f2eaea0099899b1b5a1a9d0/BinaryFourier/YoungTensor.lean), Apache-2.0 | Adapted slice induction for independent exponents, maxima at infinity and a factor per coordinate. |
| YoungCube/Lattice.lean | [Lattice.lean](https://github.com/VjekoKovac/lean-binary-fourier/blob/d7263e8cda4702b10f2eaea0099899b1b5a1a9d0/BinaryFourier/Lattice.lean), Apache-2.0 | Adapted the extension argument to real inputs and fixed dimension. Added product witnesses. |
| LICENSE | [Upstream Apache-2.0](https://github.com/VjekoKovac/lean-binary-fourier/blob/d7263e8cda4702b10f2eaea0099899b1b5a1a9d0/LICENSE) | Unchanged. No upstream root NOTICE. |
| Other sources and documentation | This project, Apache-2.0 | The statement spells out the coordinate inclusion directly. |

The pinned library by Tonći Crmarić, Vjekoslav Kovač and Shobu Shiraki supplies the finite arrays, extension identities and norm definitions. Its `BinaryFourier.young_characterization` uses equal input exponents. Only the solution imports that library. The first paper gives the dimension reduction in Lemma 2.1(i) and the necessary test (4.1). Here the two exchanged tests suffice, and their maxima can be evaluated.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.

## Verify

Use Lean v4.36.0 and [mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). With PyYAML and bubblewrap installed, run from the [repository root](https://github.com/wispiANt/lean-proofs)

```sh
python3 -I scripts/check-lean-sources.py
(cd youngcube && lake exe cache get && lake build)
python3 -I scripts/axiom-probe.py youngcube
bash scripts/verify-comparator.sh youngcube
```

Only the designated theorem in `YoungCubeChallenge.lean` has a proof hole. The project uses `YoungCubeChallenge` and `YoungCubeSolution` because the pinned binary Fourier library already defines `Challenge` and `Solution`.
