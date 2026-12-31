# Oriented cycle packing and covering

The counterexamples disprove the directed triangle bound of McDonald, Puleo and Tennenhouse and the directed cycle bound of Yuster at every fixed length k ≥ 3. They have no loops, parallel arcs or opposite pairs.

For a loopless oriented graph, let τ be the minimum number of arcs meeting every directed simple cycle of length k. A fractional packing assigns nonnegative weights to the cycle arc sets, with total weight at most one at each arc. Its value is the sum of the weights. Unit weights on disjoint cycles give an integral packing.

For fixed k ≥ 3 and a positive real C below
`(k/2)/(1 − 1/(18(2k+1)))`, there is a constant b > 0 and, at every sufficiently large order n, an oriented graph with τ at least C times the value of every fractional packing plus b n². The same proof gives the integral inequality on the same graph, the coefficient k/2, and the triangle cases C = 3/2 and C < 189/125. The last range includes nonpositive C by monotonicity.

## Sources and scope

[Jessica McDonald, Gregory J. Puleo and Craig Tennenhouse](https://arxiv.org/abs/1806.08809v2), Conjecture 1.2, p. 2, ask about the integral triangle bound on directed multigraphs. [Raphael Yuster](https://arxiv.org/abs/2312.01901v1), Conjecture 1.5, p. 3, asks about the integral k/2 bound for every sufficiently large order at each fixed k ≥ 3. The examples lie in both graph classes when k = 3. Novelty is unknown.

| Theorem in Solution.lean | Coefficient and length |
|---|---|
| YK3.oriented_gap | Positive C strictly below the displayed threshold, k ≥ 3 |
| YK3.triangle_gap | 3/2 at length three |
| YK3.triangle_range | Every real C < 189/125 at length three |
| YK3.half_gap | k/2 at each length k ≥ 3 |

The constants b and the minimum order may depend on k and C. The graph may depend on n but works simultaneously for all packings. Nothing is asserted at the upper endpoint. The arguments do not require a tournament. See the [proof guide](informal-proof.md) for the finite construction and the role of [Kalantarzadeh, Klein and Reis](https://arxiv.org/abs/2507.07943v1), Claim 2, p. 9.

## Earlier results

McDonald, Puleo and Tennenhouse prove the strict factor-two bound when a directed triangle exists (Theorem 1.1, p. 2). [Cooper, Grzesik, Kabela and Král’](https://arxiv.org/abs/1909.07120v2) give the fractional factor 1.8 and an asymptotic integral bound in Theorems 1–2, p. 2. Both estimates are compatible with the gaps here.

Earlier Lean packages by the same author give three relevant results. [YusterC4.disproof](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483/yuster-directed-c4) treats k = 4. [YusterAllK.quadratic_gap](https://github.com/wispiANt/lean-proofs/tree/52c464d724b3a280b8df9ef1b246b602466b0471/yuster-directed-cycles) gives a quadratic gap against integral packing at k/2 for every k ≥ 4. Both allow opposite arcs. [YusterSharp.lower_bound](https://github.com/wispiANt/lean-proofs/tree/4ee08c1a082bd253086356c2d5be925ddce351c6/directed-cycle-cover-factor) gives oriented fractional counterexamples for all sufficiently large k, with stronger asymptotic coefficients. The present construction works at every fixed k ≥ 3, including triangles, and gives quadratic slack against fractional packing at every sufficiently large order.

There is also an informal consequence of that earlier construction for sufficiently large k. The proof of `cycle_weight` in [YS/Host.lean](https://github.com/wispiANt/lean-proofs/blob/4ee08c1a082bd253086356c2d5be925ddce351c6/directed-cycle-cover-factor/YS/Host.lean#L158) uses only adjacency, so its labels cover closed walks even with repetitions. The proof of `sharp` in [YS/Main.lean](https://github.com/wispiANt/lean-proofs/blob/4ee08c1a082bd253086356c2d5be925ddce351c6/directed-cycle-cover-factor/YS/Main.lean#L185) gives strict slack against the explicit label bound for a coefficient of 0.53k. The blow-up argument in the proof guide therefore gives quadratic slack throughout the stated range for those large lengths. This observation about the earlier construction is separate from the formal proof here.

## Provenance

| Files | Origin and adaptation | Licence |
|---|---|---|
| YK3.lean, Challenge.lean | [YusterAllK](https://github.com/wispiANt/lean-proofs/tree/52c464d724b3a280b8df9ef1b246b602466b0471/yuster-directed-cycles), YAK/Statement.lean and YAK/Blowup.lean, with integral definitions descending from [YC4/Statement.lean](https://github.com/wispiANt/lean-proofs/blob/1ada99238495910191b7423bcb0954b878486483/yuster-directed-c4/YC4/Statement.lean). Retain integral definitions, add orientation and fractional weights, replace prime-sized fibers by arbitrary transversals. | Apache-2.0 |
| Lake and comparator files | Same development, ultimately [the length-four project](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483/yuster-directed-c4). Changed libraries and targets. | Apache-2.0 |
| Other modules | New construction, estimates and assembly. | Apache-2.0 |

## Verify

Use Lean v4.35.0-rc2 and Mathlib at `065356127b1dc0016f66b7283ce0ce2c4055aa55`. From the [repository root](https://github.com/wispiANt/lean-proofs) on Linux with Bubblewrap installed, run

```sh
(cd oriented-cycle-gaps && lake exe cache get)
scripts/check-challenge.sh oriented-cycle-gaps
(cd oriented-cycle-gaps && lake build)
python3 -I scripts/axiom-probe.py oriented-cycle-gaps
scripts/verify-comparator.sh oriented-cycle-gaps
```

Challenge.lean contains the definitions and four intentional specification placeholders. Solution.lean imports the proof independently. The comparator checks the statements and restricts axioms to propext, Classical.choice and Quot.sound.

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
