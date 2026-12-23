module

public import YS.Fourier
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum.RealSqrt

@[expose] public section

/-! # The upper bound for every `k` -/

namespace YusterSharp

open Finset

namespace MultiDigraph

variable {V A : Type} [Fintype V] [Fintype A] (G : MultiDigraph V A) {k : ℕ} {w : A → ℝ}

/-- Every fractional cover rounds to a cover with loss `c* k`. -/
theorem exists_cover_le (hk : 2 ≤ k) (hw : ∀ a, 0 ≤ w a) {x : A → ℝ} (hx : G.IsFracCover k x) :
    ∃ U, G.IsCover k U ∧ ∑ a ∈ U, w a ≤ cStar * k * ∑ a, w a * x a := by
  obtain ⟨U, hU, h1⟩ := G.exists_cover (k := k) (w := w) (by omega)
  refine ⟨U, hU, h1 ▸ ?_⟩
  have h2 : 0 ≤ k * ∑ a, w a * x a :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun a _ => mul_nonneg (hw a) (hx.1 a))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h3 : 0 < ε / (k * ∑ a, w a * x a + 1) := by positivity
  obtain ⟨U', hU', h4⟩ := G.round (admFin_of_lt (lt_add_of_pos_right cStar h3)) hk hw hx
  refine (G.tau_le_sum hU').trans (h4.trans ?_)
  have h5 : ε / (k * ∑ a, w a * x a + 1) * (k * ∑ a, w a * x a) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

variable [DecidableEq A]

/-- **Upper bound.** `τ_k ≤ c* k ν*_k` for all `k ≥ 2` and all arc weights. -/
theorem tau_le_cStar (hk : 2 ≤ k) (hw : ∀ a, 0 ≤ w a) :
    G.tau k w ≤ cStar * k * G.nuStar k w := by
  have h1 : 0 < cStar := by linarith [half_le_cStar]
  have h2 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  exact G.of_rounding (by omega) hw (mul_pos h1 h2) fun x hx => G.exists_cover_le hk hw hx

theorem tau_le_of_cStar_le {c : ℝ} (hc : cStar ≤ c) (hk : 2 ≤ k) (hw : ∀ a, 0 ≤ w a) :
    G.tau k w ≤ c * k * G.nuStar k w :=
  (G.tau_le_cStar hk hw).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)) (G.nuStar_nonneg (by omega) hw))

omit [Fintype V] in
/-- Both optima are attained. -/
theorem exists_optimal (hk : 2 ≤ k) (hw : ∀ a, 0 ≤ w a) :
    (∃ U, G.IsCover k U ∧ ∑ a ∈ U, w a = G.tau k w) ∧
      ∃ y, G.IsFracPacking k w y ∧ ∑ C, y C = G.nuStar k w := by
  obtain ⟨U, hU, h⟩ := G.exists_cover (k := k) (w := w) (by omega)
  obtain ⟨y, hy, h1⟩ := G.strong_duality (k := k) hw fun x hx => G.nuStar_le hw hx
  exact ⟨⟨U, hU, h.symm⟩, y, hy, (hy.le_nuStar (by omega)).antisymm h1⟩

/-- `τ_k ≤ 0.545 k ν*_k`. -/
theorem tau_le_545 (hk : 2 ≤ k) (hw : ∀ a, 0 ≤ w a) :
    G.tau k w ≤ 0.545 * k * G.nuStar k w := G.tau_le_of_cStar_le cStar_le_545 hk hw

/-- `τ_k ≤ (2 - √2) k ν*_k`. -/
theorem tau_le_sqrt (hk : 2 ≤ k) (hw : ∀ a, 0 ≤ w a) :
    G.tau k w ≤ (2 - √2) * k * G.nuStar k w := by
  refine G.tau_le_of_cStar_le (cStar_le_545.trans ?_) hk hw
  have : √2 ≤ 1.455 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  linarith

/-- `τ_3 ≤ 1.635 ν*_3`. -/
theorem tau_three_le (hw : ∀ a, 0 ≤ w a) : G.tau 3 w ≤ 1.635 * G.nuStar 3 w := by
  refine (G.tau_le_545 (k := 3) (by norm_num) hw).trans_eq ?_
  norm_num

end MultiDigraph

lemma isFactor_cStar {k : ℕ} (hk : 2 ≤ k) : 0 ≤ cStar * k ∧ ∀ (V A : Type) [Fintype V] [Fintype A]
    [DecidableEq A] (G : MultiDigraph V A), G.IsSimple →
      G.tau k (fun _ => 1) ≤ cStar * k * G.nuStar k fun _ => 1 :=
  ⟨mul_nonneg (by linarith [half_le_cStar]) (Nat.cast_nonneg _), fun _ _ _ _ _ G _ =>
    G.tau_le_cStar hk fun _ => zero_le_one⟩

/-- `C_k ≤ c* k`. -/
theorem bestFactor_le {k : ℕ} (hk : 2 ≤ k) : bestFactor k ≤ cStar * k :=
  csInf_le ⟨0, fun _ h => h.1⟩ (isFactor_cStar hk)

end YusterSharp
