# Conjecture 7.1 on fusible numbers (Erickson–Nivasch–Xu)

Junyan Xu proposed the construction in the Main Conjecture of [*Survey on fusible numbers* (2012), p. 4](https://arxiv.org/pdf/1202.5614v1#page=4).

A Lean 4 / Mathlib proof of Conjecture 7.1 of Erickson, Nivasch and Xu. For a fusible
number $x$ with successor $y$, partition $[x+1,y+1)$ into their windows indexed by $n\ge1$.
Every fusible number in the $n$-th window is the fusion of the $n$-th successor of $x$ with
a fusible partner. In their terminology, every fusible number is meek. The statement is
the `google-deepmind/formal-conjectures`
formalization `FusibleNumber.conj_7_1`, restated unchanged in `Challenge.lean` and proved
in full here, with no hypotheses beyond the statement and only the standard axioms.

## The theorem

A rational is fusible if it lies in the least set containing $0$ and closed under
$a \sim b = (a+b+1)/2$ for $|a-b|<1$. Let $x<y$ be fusible with no fusible number strictly
between them, put $m=y-x$ and $\ell(n)=y+1-m/2^n$. Then for every $n\ge0$ and every
fusible $q$ with $\ell(n)\le q<\ell(n+1)$, the number $2q-1-x-(2-2^{-n})m$ is fusible.

This is ENX Conjecture 7.1 at index $n+1$: $x+(2-2^{-n})m$ is the $(n+1)$-st successor
of $x$, and the displayed number is the unique $z$ with $q=s^{(n+1)}(x)\sim z$. Its
range $[x+1-m/2^n,\,x+1)$ and the legality of the fusion follow from the bounds on $q$.

## Source and proof

- J. Erickson, G. Nivasch, J. Xu, [*Fusible numbers and Peano Arithmetic*](https://doi.org/10.46298/lmcs-18(3:6)2022),
  *Logical Methods in Computer Science* **18**(3) (2022), article 6
  ([arXiv:2003.14342v9](https://arxiv.org/abs/2003.14342v9)), §7, Conjecture 7.1. The Lean
  proof uses the results and variants listed in §2 of [the proof outline](informal-proof.md).
  The rest of the proof is not taken from ENX.
- Statement: [`FormalConjectures/Paper/FusibleNumber.lean`](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Paper/FusibleNumber.lean)
  at commit `9097e2f9` (Apache-2.0). `Challenge.lean` copies the definition and the
  statement with its attribution; only the imports, attributes and test lemmas differ.

The proof is a strong induction on fusible numbers that also proves the exact height
$h(q)=h(z)+1$ of the partner. Successors, small values and integer bases are handled
directly. At a limit the remaining case is one split of the parent. A minimal failing
split is normalized and ruled out by following the walks of its operands under the
canonical descent, with a calculus of left ranks and ordered derivatives. See
[the informal proof](informal-proof.md) for the steps and the Lean module for each.

## Other proofs and partial results

Alon Amit proves the full conjecture in [*On Fusible Numbers*, Theorem 1.2, p. 2](https://hexagonmath.org/pdf/2612.02813v2#page=2).
For every fusible base and every window, the theorem gives the prescribed
operand and a fusible partner in the required interval. The [proof on p. 21](https://hexagonmath.org/pdf/2612.02813v2#page=21)
uses a description of fusible numbers in terms of binary digits.

Alper Ferudun’s [notes on A400972](https://oeis.org/A400972/a400972.txt)
give a partial result. Theorem 7 identifies the fusible numbers with the
meek construction through $5/2$. Corollary 8.3 extends this agreement
through $5/2+2^{-50}$.

Yi Yu’s preprint abstracts report the cases
[$x<1$](https://doi.org/10.5281/zenodo.24772574),
[$x\le 1$](https://doi.org/10.5281/zenodo.24802281) and
[$x<5/4$](https://doi.org/10.5281/zenodo.24802279)
under the name “Conjecture 41”. These are claims in the abstracts.
We have not verified the proofs. The theorem here ranges over all fusible bases.

## Other formalizations

[Cameron-Lyons](https://github.com/lefttosolve2/open-math-agents/tree/ebe85fe0a757731705957084d5dfae1be0f1c563) proved the zero-base case and a ladder of left endpoints in Lean. The reflection result covers the lower endpoint of the first window for positive bases. The reduction still assumes an interior case. These are partial results. We checked the source statements without rebuilding that project.

Two independent projects report Lean proofs of ENX Conjecture 7.1, published shortly
before this proof was complete (2026-12-14):
[`lpha-z/lean-fusible-numbers`](https://github.com/lpha-z/lean-fusible-numbers/commit/b6cb1d03438a77c71ae77feb4a3942ced55a8869)
(proof commit 2026-12-12, for the formal-conjectures statement) and
[`alonamit1729/fusible-numbers`](https://github.com/alonamit1729/fusible-numbers/tree/de5bd3982837cdaefede0103c5b0f18e0f279f8e)
(2026-12-13, its own formulation `Pilot.conjecture71`). We found both only after this proof
was complete, and neither was used.

## Files

- `Challenge.lean`: the statement, `FusibleNumber.conj_7_1`, with the only `sorry`.
- `Solution.lean`: the same declaration, proved from the library; it does not import the challenge.
- `Fusible.lean` and `Fusible/`: the proof library (365 modules). `Fusible/Main.lean` states
  the final theorem.

## File provenance

| File | Source and changes |
| --- | --- |
| `Challenge.lean` | [Formal Conjectures, Apache-2.0](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Paper/FusibleNumber.lean). The definition and statement are retained with a different import and without two attributes and two test lemmas. |
| `Solution.lean` | Reuses the Formal Conjectures statement of `FusibleNumber.conj_7_1` and proves it via `FusibleNumber.Main.conj_7_1`. |
| `Fusible/FusBase.lean` | Uses the same inductive definition of `IsFusible`. Section 10 of the informal proof describes the proof library. |

## Build and check

Mathlib is pinned to `065356127b1dc0016f66b7283ce0ce2c4055aa55`.

```sh
lake exe cache get
lake build
```

`Challenge.lean` is the Comparator challenge and imports only Mathlib. `Solution.lean`
proves the same declaration using `Fusible/`. From the [repository root](../), run
`bash scripts/verify-comparator.sh fusible-conjecture` to check with Lean and the bundled
NanoDa and con-ron kernels, using the supplied `comparator.json`. The permitted axioms
are `propext`, `Classical.choice` and `Quot.sound`. The package pins Lean and Mathlib at
`v4.35.0-rc2`.

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The Lean formalization was independently reviewed by Claude Opus 5.6 and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. The version supplied to Opus had the same Lean files and build inputs as this release. The version supplied to Astra had the same Lean files and build inputs as this release.

The independent statement checks preceded the documentation revisions. No human mathematical review is claimed.

Gemini contributed intermediate mathematical arguments. See `formalization.yaml`.

Author and maintainer: `wispiANt`. License: [Apache-2.0](../LICENSE).
