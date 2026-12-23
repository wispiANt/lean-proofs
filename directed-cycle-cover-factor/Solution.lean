module

public import YS.Main
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! # Solution of `Challenge.lean` -/

namespace YusterSharp

open Finset

/-- The infimum in `tau` and the supremum in `nuStar` are attained. -/
theorem optima_attained {V A : Type} [Fintype V] [Fintype A] [DecidableEq A] (G : MultiDigraph V A)
    {k : ℕ} (hk : 2 ≤ k) {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) :
    (∃ U, G.IsCover k U ∧ ∑ a ∈ U, w a = G.tau k w) ∧
      ∃ y, G.IsFracPacking k w y ∧ ∑ C, y C = G.nuStar k w :=
  G.exists_optimal hk hw

/-- **Upper bound.** `τ_k ≤ c* k ν*_k` for every finite directed multigraph with arc weights. -/
theorem upper_bound {V A : Type} [Fintype V] [Fintype A] [DecidableEq A] (G : MultiDigraph V A)
    {k : ℕ} (hk : 2 ≤ k) {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) :
    G.tau k w ≤ cStar * k * G.nuStar k w :=
  G.tau_le_cStar hk hw

/-- The rounding form: every fractional cover yields a cover. -/
theorem cover_of_fracCover {V A : Type} [Fintype V] [Fintype A] (G : MultiDigraph V A)
    {k : ℕ} (hk : 2 ≤ k) {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) {x : A → ℝ} (hx : G.IsFracCover k x) :
    ∃ U, G.IsCover k U ∧ ∑ a ∈ U, w a ≤ cStar * k * ∑ a, w a * x a :=
  G.exists_cover_le hk hw hx

/-- `τ_k ≤ 0.545 k ν*_k`. -/
theorem upper_bound_545 {V A : Type} [Fintype V] [Fintype A] [DecidableEq A] (G : MultiDigraph V A)
    {k : ℕ} (hk : 2 ≤ k) {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) :
    G.tau k w ≤ 0.545 * k * G.nuStar k w :=
  G.tau_le_545 hk hw

/-- `τ_k ≤ (2 - √2) k ν*_k`. -/
theorem upper_bound_sqrt {V A : Type} [Fintype V] [Fintype A] [DecidableEq A] (G : MultiDigraph V A)
    {k : ℕ} (hk : 2 ≤ k) {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) :
    G.tau k w ≤ (2 - √2) * k * G.nuStar k w :=
  G.tau_le_sqrt hk hw

/-- `τ_3 ≤ 1.635 ν*_3`. -/
theorem upper_bound_three {V A : Type} [Fintype V] [Fintype A] [DecidableEq A]
    (G : MultiDigraph V A) {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) :
    G.tau 3 w ≤ 1.635 * G.nuStar 3 w :=
  G.tau_three_le hw

/-- **Bounds for `c*`.** -/
theorem cStar_bounds : 0.539 < cStar ∧ cStar ≤ 0.545 :=
  ⟨lt_cStar, cStar_le_545⟩

/-- `C_k ≤ c* k`. -/
theorem bestFactor_le_cStar {k : ℕ} (hk : 2 ≤ k) : bestFactor k ≤ cStar * k :=
  bestFactor_le hk

/-- **Sharpness.** For every `c < c*` and every large `k`, some finite simple digraph without
2-cycles has `τ_k > c k ν*_k`. -/
theorem lower_bound {c : ℝ} (hc : c < cStar) : ∃ k₀ : ℕ, ∀ k ≥ k₀,
    ∃ (V A : Type) (_ : Fintype V) (_ : Fintype A) (_ : DecidableEq A) (G : MultiDigraph V A),
      G.IsSimple ∧ (∀ a b, ¬ (G.src a = G.tgt b ∧ G.tgt a = G.src b)) ∧
        c * k * G.nuStar k (fun _ => 1) < G.tau k fun _ => 1 :=
  sharp hc

/-- **The constant.** `C_k / k → c*`. -/
theorem bestFactor_limit :
    Filter.Tendsto (fun k : ℕ => bestFactor k / k) Filter.atTop (nhds cStar) :=
  tendsto_bestFactor

end YusterSharp
