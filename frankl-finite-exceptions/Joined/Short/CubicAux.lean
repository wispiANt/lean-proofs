module

public import Joined.Short.CubicPart

@[expose] public section

/-! Finite facts for the assembly of 27.1(a). -/

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowShort

/-- `|c_x| ≤ 2 M + 1` (24.1). -/
theorem projected_abs {a : Parameters} {b : Split a} {D : Family a.n} {M L : ℕ} {μ : ℝ}
    {c : Fin a.n → ℝ} (hf : (familyTests b D M L).Valid)
    (hp : (familyTests b D M L).Projected μ c)
    (h₁ : 0 < b.K) (h₂ : b.K < b.m) (h₃ : 0 < b.g) (h₄ : b.g < b.N) (x : Fin a.n) :
    |c x| ≤ 2 * M + 1 := by
  have hproj : CutoffProjection b M (fun j X =>
      if (familyTests b D M L).test (0 : Fin 1) j X then (1 : ℝ) else 0) μ c := by
    refine ⟨hp.1, ?_, fun d hd => ?_⟩
    · have h := hp.2.1
      rw [familyTests_average_cutoff (D := D) (M := M) (L := L)
        fun o t => (t : ℝ) - μ - score c ((chainOfOrders o).row 0)] at h
      simp only [meanCutoff_family hf]
      exact h
    · have h := hp.2.2 d hd
      rw [familyTests_average_cutoff (D := D) (M := M) (L := L)
        fun o t => ((t : ℝ) - μ - score c ((chainOfOrders o).row 0)) *
          score d ((chainOfOrders o).row 0)] at h
      simp only [meanCutoff_family hf]
      exact h
  have := (cutoff_coefficients a b M L _ (hf.2.2 (0 : Fin 1)) h₁ h₂ h₃ h₄ μ c hproj).2.2.2 x
  linarith

/-- The absorption: `A 𝖰 / 16000 ≤ C 𝖣₁ + (𝖰 + 𝖣₁) / 32000`. -/
theorem absorb_cubic {A Q D μ td X x W : ℝ} (hA : 1 ≤ A) (hQ : 0 ≤ Q) (htd : 0 ≤ td)
    (hD : D = 1 + |μ| + td) (hW : W * x ≤ 1/32000) (h : A * Q / 16000 ≤ X - μ)
    (hX : X = 2 + 161 * td + W * x * (Q + D)) : Q ≤ 5200000 / A * D := by
  have hD₁ : 1 ≤ D := by rw [hD]; linarith [abs_nonneg μ]
  have h₁ : W * x * (Q + D) ≤ 1/32000 * (Q + D) := mul_le_mul_of_nonneg_right hW (by linarith)
  have h₂ := neg_abs_le μ
  have h₃ : A * Q / 16000 ≤ 162 * D + Q / 32000 := by rw [hD] at *; linarith [abs_nonneg μ]
  have h₄ : Q ≤ A * Q := le_mul_of_one_le_left hQ hA
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

/-- The smallness needed from `ξ = M²/K`. -/
theorem small_scale {A F T ε W : ℝ} (hA : 0 ≤ A) (hF : 0 ≤ F) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ ξ : ℝ, 0 ≤ ξ → ξ < 1 / Z → 54 * A * ξ ≤ 1 ∧ 4 * A * F * ξ ≤ 1 ∧
      2592 * T * A^2 * F * ξ ≤ 1 ∧ 16 * F / ε * ξ ≤ 1 ∧ (32000 * W)^2 * ξ ≤ 1 ∧ ξ ≤ 1 := by
  have p₁ : 0 ≤ 54 * A := by positivity
  have p₂ : 0 ≤ 4 * A * F := by positivity
  have p₃ : 0 ≤ 2592 * T * A^2 * F := by positivity
  have p₄ : 0 ≤ 16 * F / ε := by positivity
  have p₅ : 0 ≤ (32000 * W)^2 := sq_nonneg _
  have hZ : 0 < 54 * A + 4 * A * F + 2592 * T * A^2 * F + 16 * F / ε + (32000 * W)^2 + 1 := by
    positivity
  refine ⟨_, hZ, fun ξ h₀ h => ?_⟩
  rw [lt_div_iff₀ hZ] at h
  have q₁ := mul_nonneg p₁ h₀
  have q₂ := mul_nonneg p₂ h₀
  have q₃ := mul_nonneg p₃ h₀
  have q₄ := mul_nonneg p₄ h₀
  have q₅ := mul_nonneg p₅ h₀
  have e : ξ * (54 * A + 4 * A * F + 2592 * T * A^2 * F + 16 * F / ε + (32000 * W)^2 + 1) =
    54 * A * ξ + 4 * A * F * ξ + 2592 * T * A^2 * F * ξ + 16 * F / ε * ξ + (32000 * W)^2 * ξ + ξ := by
    ring
  rw [e] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The root offset leaves room for `⌊r / 1000⌋` marks. -/
theorem root_room {r t J q : ℕ} (hr : 2000 ≤ r) (ht : r ≤ 100 * t) (hJ : 8 ≤ J)
    (hq : 1000 * J < q) : r / 1000 ≤ t - (J * r / q + 1) := by
  have h₁ : J * r / q ≤ r / 1000 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h₂ : J * r / q * q ≤ J * r := Nat.div_mul_le_self _ _
    have h₃ : J * r / q * (1000 * J) ≤ J * r / q * q := Nat.mul_le_mul_left _ hq.le
    have h₄ : J * (J * r / q * 1000) ≤ J * r := by
      calc _ = J * r / q * (1000 * J) := by ring
        _ ≤ _ := h₃.trans h₂
    exact Nat.le_of_mul_le_mul_left h₄ (by omega)
  omega

/-- A part has at most `4 r k` labels. -/
theorem part_size {r k m : ℕ} (hr : 0 < r) (hk : 2 ≤ k) (hkm : k ≤ m)
    (h : 1 / (4 * (r : ℝ)) ≤ (k : ℝ) * (m - k) / (m * (m - 1))) :
    k < m ∧ (m : ℝ) ≤ 4 * r * k := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  constructor
  · by_contra hcon
    have : m = k := le_antisymm (not_lt.mp hcon) hkm
    rw [this, sub_self, mul_zero, zero_div] at h
    exact absurd h (not_le.mpr (by positivity))
  · have h₁ : (k : ℝ) * (m - k) / (m * (m - 1)) ≤ k / m := by
      rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
      have : (k : ℝ) * m * (m - k) ≤ k * m * (m - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) (by linarith))
      linarith
    have h₂ := h.trans h₁
    rw [div_le_div_iff₀ (by positivity) (by linarith)] at h₂
    linarith

end WindowShort
