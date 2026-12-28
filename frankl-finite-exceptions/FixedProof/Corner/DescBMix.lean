module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Layer against cube, the discrete part of the end comparison (6.3): no family, no Gamma function.
`W`, `w` are the atoms of layer and cube, `u` a nonincreasing profile. If `W a / w a` grows fast enough below `k`, then the
fractional ball at `k` with the layer mass of the profile has at most the cube mass of the profile. -/
open Finset
namespace Corner

/-- second against first moment of a sequence with geometric decay -/
theorem moment2 {c : ℕ → ℝ} {ρ : ℝ} (h0 : ∀ j, 0 ≤ c j) (hρ0 : 0 ≤ ρ) (k : ℕ) (h : ∀ j, j + 1 < k → c (j + 1) ≤ ρ * c j) :
    (1 - ρ) * ∑ j ∈ range k, ((j:ℝ) + 1) ^ 2 * c j ≤ 2 * ∑ j ∈ range k, ((j:ℝ) + 1) * c j := by
  have key : ∀ n, n + 1 ≤ k → (1 - ρ) * ∑ j ∈ range n, ((j:ℝ) + 1) ^ 2 * c j + (n:ℝ) ^ 2 * c n ≤ 2 * ∑ j ∈ range n, ((j:ℝ) + 1) * c j := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have a := ih (by omega)
      have b := mul_le_mul_of_nonneg_left (h n (by omega)) (sq_nonneg ((n:ℝ) + 1))
      rw [sum_range_succ, sum_range_succ]
      push_cast
      have := h0 n
      linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have a := key n le_rfl
  rw [sum_range_succ, sum_range_succ]
  have := h0 n
  have : 0 ≤ ρ * (((n:ℝ) + 1) ^ 2 * c n) := by positivity
  linarith

/-- **the mixing step** -/
theorem mix {k m : ℕ} (hk : k ≤ m) {W w u : ℕ → ℝ} {θ G B ρ : ℝ} (hW : 0 < W k) (hw : 0 < w k) (hw0 : ∀ a, a < k → 0 ≤ w a)
    (hu1 : ∀ a, u a ≤ 1) (hu : ∀ a, u (a + 1) ≤ u a)
    (hup : ∀ a, k ≤ a → a ≤ m → W a * w k * u a ≤ W k * w a * u a)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hB : 0 ≤ B) (hG : 2 * B ≤ (1 - ρ) * G) (hd : ∀ a, a + 1 < k → w a ≤ ρ * w (a + 1))
    (hr : ∀ j, j < k → w (k - 1 - j) / w k * (1 + G * ((j:ℝ) + 1) - B * ((j:ℝ) + 1) ^ 2) ≤ W (k - 1 - j) / W k)
    (hθ : ∑ a ∈ range (m + 1), W a * u a = ∑ a ∈ range k, W a + θ * W k) :
    ∑ a ∈ range k, w a + θ * w k ≤ ∑ a ∈ range (m + 1), w a * u a := by
  -- below `k`
  have low : 0 ≤ ∑ a ∈ range k, (1 - u a) * (W a / W k - w a / w k) := by
    rw [← sum_range_reflect]
    set c : ℕ → ℝ := fun j => if j < k then (1 - u (k - 1 - j)) * (w (k - 1 - j) / w k) else 0 with hc
    have c0 : ∀ j, 0 ≤ c j := fun j => by
      simp only [hc]; split
      · rename_i h
        exact mul_nonneg (by linarith [hu1 (k - 1 - j)]) (div_nonneg (hw0 _ (by omega)) hw.le)
      · exact le_rfl
    have cd : ∀ j, j + 1 < k → c (j + 1) ≤ ρ * c j := fun j h => by
      simp only [hc]
      rw [ite_eq_left h, if_pos (by omega)]
      have e : k - 1 - j = k - 1 - (j + 1) + 1 := by omega
      have a1 := hu (k - 1 - (j + 1))
      have a2 := hd (k - 1 - (j + 1)) (by omega)
      rw [← e] at a1 a2
      have a3 := hu1 (k - 1 - (j + 1))
      calc (1 - u (k - 1 - (j + 1))) * (w (k - 1 - (j + 1)) / w k) ≤ (1 - u (k - 1 - j)) * (ρ * w (k - 1 - j) / w k) := by
            refine mul_le_mul (by linarith) (div_le_div_of_nonneg_right a2 hw.le) (div_nonneg (hw0 _ (by omega)) hw.le) (by linarith)
        _ = _ := by ring
    have M := moment2 c0 hρ0 k cd
    have S1 : 0 ≤ ∑ j ∈ range k, ((j:ℝ) + 1) * c j := sum_nonneg fun j _ => mul_nonneg (by positivity) (c0 j)
    have a : G * ∑ j ∈ range k, ((j:ℝ) + 1) * c j - B * ∑ j ∈ range k, ((j:ℝ) + 1) ^ 2 * c j ≤
        ∑ j ∈ range k, (1 - u (k - 1 - j)) * (W (k - 1 - j) / W k - w (k - 1 - j) / w k) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun j hj => ?_
      have hj := mem_range.1 hj
      simp only [hc]
      rw [ite_eq_left hj]
      have := mul_le_mul_of_nonneg_left (hr j hj) (show 0 ≤ 1 - u (k - 1 - j) by linarith [hu1 (k - 1 - j)])
      linarith
    refine le_trans ?_ a
    have b1 := mul_le_mul_of_nonneg_left M hB
    have b2 := mul_le_mul_of_nonneg_right hG S1
    have : 0 ≤ (1 - ρ) * (G * ∑ j ∈ range k, ((j:ℝ) + 1) * c j - B * ∑ j ∈ range k, ((j:ℝ) + 1) ^ 2 * c j) := by linarith
    exact nonneg_of_mul_nonneg_right this (by linarith)
  have up : ∑ a ∈ Ico k (m + 1), W a * u a / W k ≤ ∑ a ∈ Ico k (m + 1), w a * u a / w k := by
    refine sum_le_sum fun a ha => ?_
    obtain ⟨h1, h2⟩ := mem_Ico.1 ha
    rw [div_le_div_iff₀ hW hw]
    linarith [hup a h1 (by omega)]
  have e1 := sum_range_add_sum_Ico (fun a => W a * u a) (show k ≤ m + 1 by omega)
  have e2 := sum_range_add_sum_Ico (fun a => w a * u a) (show k ≤ m + 1 by omega)
  have e3 : ∑ a ∈ range k, (1 - u a) * (W a / W k - w a / w k) = (∑ a ∈ range k, W a - ∑ a ∈ range k, W a * u a) / W k
      - (∑ a ∈ range k, w a - ∑ a ∈ range k, w a * u a) / w k := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, sum_div, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [← sum_div, ← sum_div] at up
  rw [e3] at low
  have f1 : ∑ a ∈ Ico k (m + 1), W a * u a = ∑ a ∈ range k, W a - ∑ a ∈ range k, W a * u a + θ * W k := by linarith
  rw [f1, add_div, mul_div_assoc, div_self hW.ne'] at up
  have f2 : ∑ a ∈ range k, w a + θ * w k - ∑ a ∈ range (m + 1), w a * u a =
      ((∑ a ∈ range k, w a - ∑ a ∈ range k, w a * u a) / w k + θ - (∑ a ∈ Ico k (m + 1), w a * u a) / w k) * w k := by
    rw [← e2]; field_simp; ring
  have : (∑ a ∈ range k, w a - ∑ a ∈ range k, w a * u a) / w k + θ - (∑ a ∈ Ico k (m + 1), w a * u a) / w k ≤ 0 := by linarith
  have := mul_nonpos_of_nonpos_of_nonneg this hw.le
  linarith

end Corner
