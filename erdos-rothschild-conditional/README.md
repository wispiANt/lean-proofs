# Erdős–Rothschild problem for (k+1, k): Conjecture 1.14 of Pikhurko–Staden, conditional on two published theorems

**This is a conditional result, not a proof of the conjecture.** Lean proves that Conjecture 1.14 of Pikhurko and Staden follows from two theorems of the same paper.

- **Assumed, not formalized here.** Theorem 5.2 and the "furthermore" (perfect-colouring) part of Theorem 2.12, both for the pair (k+1, k) at every k ≥ 3. The second assumption also uses Lemma 1.8 of Pikhurko–Staden, *Stability for the Erdős–Rothschild problem* (2023), which identifies the unique optimal solution for two colours. All three are published.
- **What Lean proves.** `(∀ r ≥ 2, Hyp52 r ∧ Hyp212 r) → Conj114`, where `r = k − 1`. `Hyp52` keeps the structural conclusion and the upper bound of Theorem 5.2. `Hyp212` keeps the count of Theorem 2.12 with the coarsening, the size bound and the red-block clause of perfection. Each is implied by the published theorem. `Conj114` states all three assertions of the conjecture.
- **Proved without the assumptions.** The numerical half: ℓ* is unique and lies in [2, k − 1]; for every k ≥ 3 the balanced shape beats every other candidate by a fixed factor; and F(n; k+1, k) ≥ (1 − o(1)) f(k, j, ℓ*) 2^{t_{k−1}(n)} for n ≡ j (mod k − 1).

**Conjecture 1.14.** For k ≥ 3 and 0 ≤ j ≤ k − 1, let f(k, j, ℓ) = 2^{−C(ℓ,2)} (k − 1 − (j − ℓ)/2)^ℓ if ℓ ≤ j, and 2^{j − C(ℓ+1,2)} (k − 1 + ℓ − j)^ℓ if j < ℓ ≤ k − 1. The conjecture has three parts:

- f(k, j, ·) has a unique maximiser ℓ* on 0, …, k − 1;
- for n ≡ j (mod k − 1), the largest number of red/blue edge colourings of an n-vertex graph with no red K_{k+1} and no blue K_k is F(n; k+1, k) = (1 + o(1)) f(k, j, ℓ*) 2^{t_{k−1}(n)};
- for large n, the unique extremal graph is complete k-partite, with one part of size ℓ* and the other parts as equal as possible.

**Source.** O. Pikhurko and K. Staden, [*Exact solutions to the Erdős–Rothschild problem*](https://doi.org/10.1017/fms.2023.117), Forum of Mathematics, Sigma 12 (2024) e8, arXiv:2108.12789. The paper proves the conjecture for 3 ≤ k ≤ 10 (its Theorem 1.15), using a computer check of its Proposition 5.3(iii). The route here is the paper's Section 5. What this package adds is a proof of that comparison for every k ≥ 3, with no computation, and a Lean proof of the whole implication. Section 7 of [the informal proof](informal-proof.md) gives the details. That section also notes that the published proof of Theorem 5.2 uses a computer check for 3 ≤ k ≤ 7.

**Proof idea.** Write r = k − 1 and n = rd + j with 0 ≤ j < r (the case j = r is the case j = 0). By the assumed Theorem 5.2, every sufficiently large extremal graph is complete k-partite, with one small part of size 2 ≤ ℓ ≤ 2r and r large parts of sizes d + b_i with spread at most 2r. By the assumed part of Theorem 2.12, at least a fraction 1 − 2^{−εn} of its valid colourings have the coarsening, the size bound and the red blocks of a perfect colouring. In each of these, every small vertex sends only red edges to some whole large part. A union bound over the large parts then gives (1 − 2^{−εn}) F(n)/2^{t_r(n)} ≤ H(ℓ; b), where H does not depend on d. Shortening the small part or smoothing the large parts strictly raises H at any shape with ℓ > r or spread at least 2, so a maximiser of H has ℓ ≤ r and balanced large parts. There H equals f(k, j, ℓ), whose consecutive ratios decrease and never equal one, so the peak ℓ* is unique and beats every other shape by a fixed factor. The matching lower bound F(n) ≥ (1 − o(1)) f(k, j, ℓ*) 2^{t_r(n)} needs no assumption, and the two bounds give the limit and the extremal graph. See [the informal proof](informal-proof.md).

**Files.**
- `Challenge.lean`: the definitions (`ErdosRothschild.Optimisation.f`, `ErdosRothschild.F`, `ErdosRothschild.Fmax`, `ErdosRothschild.Conj114`, `ErdosRothschild.Hyp52`, `ErdosRothschild.Hyp212` and their parts), each with a comment naming the paper item it states, and the statement `ErdosRothschild.conjecture_1_14_conditional`, with a deliberate proof placeholder.
- `Solution.lean`: the same statement, proved by the library.
- `ErdosRothschild.lean` and `ErdosRothschild/`: the proof library.
  - `Defs` holds the Challenge definitions (Challenge.lean without the theorem); `Colourings` and `Statement` build on them.
  - `Optimisation`, `UnitGain`, `LengthMove`, `StrictMove`, `Agreement`, `BoxDominance` and `Normalisation` do the optimisation.
  - `HostCount` and `HostBounds` count colourings of the candidate graphs.
  - `Stability` and `RedBlock` apply the two assumptions.
  - `UpperEstimate`, `Assembly` and `Main` assemble the result.

## Verify

From this folder, using the pinned toolchain (`leanprover/lean4:v4.35.0-rc2`, Mathlib tag `v4.35.0-rc2`, commit `065356127b1d`, pinned in `lake-manifest.json`):

```sh
lake exe cache get
lake build
```

The solution theorem `ErdosRothschild.conjecture_1_14_conditional` depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The two published theorems enter only as its hypothesis, never as axioms. The deliberate `sorry` is confined to `Challenge.lean`. [Comparator](https://github.com/leanprover/comparator), run with `comparator.json`, checks that `Solution.lean` proves exactly the Challenge statement with these axioms. It also replays the proof with the Lean kernel, NanoDa and con-ron.

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

AI agent sessions (GPT-6.3 Astra and Claude Opus 5.5), directed by wispiANt, did the work:

- one GPT-6.3 Astra session directed the research and reviewed the returned work, and a second GPT-6.3 Astra session found and wrote the paper proof of the implication;
- Claude Opus 5.5 sessions reviewed that proof, wrote this formalization and wrote the write-up.

See `formalization.yaml`.

[Repository root](../)
