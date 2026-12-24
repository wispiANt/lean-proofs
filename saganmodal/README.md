# Modal chains for bounded compositions

Every principal ideal of strong compositions has a partition into saturated chains that all meet one rank. This answers both parts of [Bruce E. Sagan’s Question 3.6, p. 7](https://arxiv.org/pdf/0707.1052v1#page=7). Sagan already proved rank unimodality in Theorem 3.3. The additional requirement is to realize the inequalities by disjoint paths along covers.

| Result in `Solution.lean` | Scope |
|---|---|
| `Sagan.modal` | Every finite list of positive caps, including the empty list |
| `Sagan.rectangle` | Every positive height k and width l, with k copies of l |

For caps (2,1,4), the list (2,1) fits and (2,4) fails at position two. A list can end early. It cannot skip a cap or contain a zero. The empty list always fits. Compare lists coordinatewise after padding on the right with zeros. Rank is the sum.

In [Challenge.lean](Challenge.lean), each member gets a label. The nonempty fibers partition the ideal. Each contains a member at the same rank m and at most one member at each rank. From either side of m the definition requires a cover step in the fiber toward m. Iteration reaches m, and uniqueness at each rank makes these paths a single saturated chain. Conversely one can label each chain of a modal decomposition by its member at m.

The [proof](informal-proof.md) constructs fractional matchings, applies Hall’s theorem and joins the matchings at a mode. It gives no formula for the mode.

## Question and prior results

Bruce E. Sagan posed both questions in [*Compositions inside a rectangle and unimodality*, arXiv:0707.1052v1, §3.3](https://arxiv.org/pdf/0707.1052v1#page=7). The [journal version](https://doi.org/10.1007/s10801-008-0140-5), *Journal of Algebraic Combinatorics* **29** (2009), 405–411, retains Theorem 3.3. On p. 410 it asks informally for a rectangle decomposition or one in a related poset with the same ranks. It omits the numbered question and the general case. The proof here adapts the first-part recurrence from Theorem 3.3.

**Two caps.** A special case follows from Thomas McConville, Bruce E. Sagan and Clifford Smyth, [*On a rank-unimodality conjecture of Morier-Genoud and Ovsienko*](https://doi.org/10.1016/j.disc.2021.112483), *Discrete Mathematics* **344** (2021), 112483. The [proof of Theorem 4.1, p. 10](https://arxiv.org/pdf/2008.13232v1#page=10) decomposes a product of two chains with an extra maximum into nested saturated chains.

For caps $(u,v)$ with $u\ge 2$, take fence segments of lengths $u-1$ and $v$. Map each nonempty list to $(u-x_1,v-x_2)$, taking $x_2=0$ for a missing part. This reverses order bijectively onto $[0,u-1]\times[0,v]$. Send the empty list to the extra maximum. The two ranks sum to $u+v$ at corresponding vertices. Reversing the chains preserves saturation, and all their rank intervals contain the smallest interval by nesting. This gives the two-cap conclusion by duality. For $u=1$ the ideal itself is a chain. The general flow proof works independently of this construction.

## Related formalizations

PaperLib, TauCeti and LeanPool have symmetric chain constructions for products or grids. See [formalization.yaml](formalization.yaml) for pinned declarations. Each fixed length here gives a product, but its center can vary with the length. One still needs cover steps between lengths to reach a common rank. No code from those projects is used.

## Provenance

| Files | Origin and use |
|---|---|
| `Challenge.lean`, `Solution.lean`, `Sagan/*.lean` | Original Lean development for this question. The two modules use matching copies of the statement definitions. |
| `Sagan/Hall.lean` via `Sagan/Base.lean` | Imports [Mathlib’s finite Hall theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Hall/Finite.lean), Apache-2.0. No vendored source. |
| Build files | Standard Lake layout following [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/tree/0b86903f2555fa132465c8a5c4d9f16d9051a2e0), with dependencies pinned in the manifest. [Repository root](https://github.com/wispiANt/lean-proofs) license applies to this package. |

## Verify

Use `leanprover/lean4:v4.36.0` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (v4.36.0). In this folder run

```sh
lake exe cache get
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs) run

```sh
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb saganmodal/formalization.yaml
python3 -I scripts/axiom-probe.py saganmodal
scripts/verify-comparator.sh saganmodal
```

Only the two Challenge declarations have deliberate placeholders. Both solution proofs use only `propext`, `Classical.choice` and `Quot.sound`.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.
