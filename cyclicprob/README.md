# Cyclic probabilities of finite groups

Choose two elements independently and uniformly from a finite group. Let θ be the probability that they generate a cyclic subgroup. Write S for the set of θ over **all** finite groups.

Sayanta Chatterjee and Angsuman Das ask two questions in [§5, item 1, p. 17](https://arxiv.org/pdf/2607.13720v1#page=17) of *Cyclic Probability of a Finite Group*. The two Comparator targets in `Solution.lean` answer them.

| Question | Answer | Lean theorem |
| --- | --- | --- |
| Is S dense in some interval? | No. For every real a < b, some point of (a,b) lies outside the closure of S. | `Spectrum.no_interval` |
| Are there isolated accumulation points, as for commuting probabilities? | Yes. Some accumulation point of S is isolated among accumulation points of S. | `Spectrum.isolated_limit` |

Definition 1.1 on p. 2 counts ordered pairs with replacement. The diagonal contributes |G| successful pairs. The denominator is |G|², and the probability is computed in ℚ before casting to ℝ. A finite group in any universe can be transported to a group on Fin n, so type zero suffices.

The isolation theorem is existential. It implies that the derived set is nonempty and S is infinite. Finite examples check the counting convention but cannot establish either topological answer.

**The case 1/2 already follows from the paper** by Table 2 on p. 4 and Theorem 3.3 and Lemma 3.2 on p. 10. For k ≥ 1 the groups $C_{2^k} \times C_2$ give $1/2 + 2^{-(2k+1)}$. These values decrease to 1/2 and exhaust the noncyclic values above it. Cyclic groups give 1, and the interval (7/16,1/2) contains no values. The Lean proof uses a general gap argument and does not specify the isolated point.

## Supporting results

* `Spectrum.index_bound` chooses an element of maximum order. If its cyclic subgroup has index m, then 4mθ² ≤ 9 and θ is a sum of at most (m!)² unit fractions. A zero denominator in the list encoding contributes zero and can be discarded.
* `Spectrum.rational_closure` proves every point of the real closure is rational.
* `Spectrum.order_type` and `Spectrum.abelian_order_type` give decreasing order type ω^ω, already for finite abelian groups. These concern the attained values. The proofs do not decide membership for each rational.

The [proof guide](informal-proof.md) explains the coset calculation and how limiting a sum removes a term. `Challenge.lean` contains the independent statements. `Spectrum/Statement.lean` repeats their definitions, `Spectrum.lean` assembles the supporting results, and `Solution.lean` applies them.

## Credit and provenance

Patrick, Sherman, Sugar and Wepsic [studied the pair probability in 1993](https://www.irishmathsoc.org/bull31/bull31_22-27.pdf). Shrabani Das, Ahmad Erfanian and Rajat Kanti Nath express the same probability as a normalized edge count under the name [cyclicity degree](https://arxiv.org/abs/2412.05494v1) (Theorem 3.5). Chatterjee and Das give the weight identity in Proposition 2.2.

Charles Perrault and Gemini Carbon 4 [formalized the identity and studied thresholds](https://github.com/Charles-Perrault/Charles-Perrault.github.io/blob/edde45917afcbafb73afe834770291fee661fd57/mathematical-proofs/cyclic-probability-thresholds/paper.tex). Their separate nilpotent spectrum development includes the two-power examples. PaperLib's [complete enhanced power graph criterion](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/GroupTheory/PowerGraph/Basic.lean#L315) corresponds to θ = 1.

For commuting probabilities, [Eberhard](https://arxiv.org/abs/1411.0848v3) developed the unit fraction approach and [Browning](https://arxiv.org/abs/2201.09402v4) obtained the exact order type. Generating a cyclic subgroup implies commuting, but the reverse can fail even in the Klein four group.

| Files | Source and terms | Changes |
| --- | --- | --- |
| `CyclicProbability/Basic.lean` | [Perrault archive at edde45917afcbafb73afe834770291fee661fd57](https://github.com/Charles-Perrault/Charles-Perrault.github.io/blob/edde45917afcbafb73afe834770291fee661fd57/mathematical-proofs/cyclic-probability-thresholds/paper-and-lean.zip), © 2026 Lean Research Lab, Lean Proof Worker 4.2, Apache-2.0 | Added module header, change notice, public imports and exposed public section. Proofs unchanged. |
| `LICENSE` | [Apache-2.0 text](https://github.com/wispiANt/lean-proofs/blob/a6f66a6b8734f76c9ba1ebd01f55f0ba5c4d55b8/LICENSE) | Unchanged. The archive contains no separate NOTICE. |
| Other Lean files and documentation | This project, Apache-2.0 | Written for these questions. |

Archive SHA-256 `5c7527495cfc027901f7baccbac8f9c9e9ae255295f15fcb3a74df5699b479ee`. Only Basic is included from the archive.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.

## Verify

Use Lean v4.36.0 and [mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). From the [repository root](https://github.com/wispiANt/lean-proofs) with PyYAML and bubblewrap installed, run

```sh
python3 -I scripts/check-lean-sources.py
(cd cyclicprob && lake exe cache get && lake build)
python3 -I scripts/axiom-probe.py cyclicprob
bash scripts/verify-comparator.sh cyclicprob
```

Only the two designated Challenge statements have deliberate proof holes.
