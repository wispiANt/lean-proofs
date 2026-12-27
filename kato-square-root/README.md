# The Kato square root theorem on ℝⁿ

This project formalizes the solution by [Auscher, Hofmann, Lacey, McIntosh and Tchamitchian](https://doi.org/10.2307/3597201) in Lean 4. The statement follows Theorem 1.4 of the [author manuscript](https://maths-people.anu.edu.au/~alan/papers/AHLMcT.pdf) revised July 5, 2001, pp. 2–3. [Tosio Kato](https://doi.org/10.2969/jmsj/01330246) posed the abstract question in Remark 1 on p. 268. The discussion after Theorem 1.4 credits Alan McIntosh with its refinement and explains the elliptic case treated here.

## Statement

Fix a dimension n ≥ 1 and real bounds 0 < λ ≤ Λ. Let A be an almost everywhere measurable field of complex n by n matrices. At almost every point it satisfies

    Re ⟨ξ, Aξ⟩ ≥ λ ‖ξ‖²     and     |⟨ζ, Aξ⟩| ≤ Λ ‖ξ‖ ‖ζ‖

for all complex vectors ξ and ζ. No symmetry or continuity is assumed. The maximal accretive realization L of −div(A∇) on complex L² is unique, as is its maximal accretive square root R. Then

    D(R) = H¹(ℝⁿ),        C⁻¹ ‖∇u‖₂ ≤ ‖Ru‖₂ ≤ C ‖∇u‖₂.

The same positive C works for every such A at the fixed n, λ and Λ. The weak gradient is defined by integration against smooth compactly supported test functions. The square is an equality of operator graphs, including domains.

[Challenge.lean](Challenge.lean) embeds the statement definitions and contains the target stub. [Solution.lean](Solution.lean) proves `Kato.kato_square_root` using [the same definitions](Kato/Statement.lean). The [proof outline](informal-proof.md) explains the dyadic estimates and the argument for the adjoint that supplies the reverse bound. The proof also draws on [Axelsson, Keith and McIntosh, §5](https://arxiv.org/abs/math/0412321v2).

## Verify

Use Lean v4.38.0-rc2 and the checked-in Lake manifest, which pins Mathlib at `3b556f815b813d7d43e156c4ffc2c07abb413ce0`. From this folder run

```sh
lake exe cache get
lake cache get --package=TauCeti --mappings-only
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs), use a verifier compatible with Lean v4.38.0-rc2. This toolchain bundles con-ron and omits NanoDa. A wrapper requiring nanoda_bin will stop before verification.

```sh
scripts/check-challenge.sh kato-square-root
scripts/verify-comparator.sh kato-square-root
```

## Related work in Lean

An [earlier version](https://github.com/journeyseeker29-dotcom/TauCeti/blob/ef7f7b1973ef9f344d9c86043c4fab5360191034/TauCeti/Analysis/PDE/Kato/Operator.lean) of the Tau Ceti development proves resolvent identities and accretivity. The [operator construction in a Tau Ceti fork](https://github.com/journeyseeker29-dotcom/TauCeti/blob/6820cab62afa4f2b714d0e54f51731b1e1f8d300/TauCeti/Analysis/PDE/Kato/Operator.lean) treats maximal accretivity and uniqueness. The square root estimate for arbitrary complex elliptic fields requires a further argument. [The metadata](formalization.yaml) also identifies related work on weighted energy estimates, on self-adjoint forms and on accretive operators with bounded inverse.

## Provenance

| Files | Source and use | Licence |
|---|---|---|
| Kato/Principal/Tools.lean | [Tau Ceti, InfiniteSum.lean](https://github.com/TauCetiProject/TauCeti/blob/f4d86a5ada6bf2f8ccef9ea25041e6aafa12a58b/TauCeti/MeasureTheory/Function/Lp/InfiniteSum.lean). The indicator sum adapts MeasureTheory.MemLp.sum_toLp_indicator and MeasureTheory.MemLp.hasSum_toLp_indicator to L², with measurable pieces covering the space and the finite sum argument inlined. | Apache-2.0 |
| Library imports | [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/f4d86a5ada6bf2f8ccef9ea25041e6aafa12a58b) supplies analysis and dyadic lemmas. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/3b556f815b813d7d43e156c4ffc2c07abb413ce0) supplies the foundational theory. Both are Lake dependencies. | Apache-2.0 |
| Remaining Lean code and exposition | Written for this formalization. | [Apache-2.0](../LICENSE) |

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development. No human mathematical review is claimed.
