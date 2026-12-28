module

public import Joined.Recover.RankThresholdTransfer

@[expose] public section

open Finset Classical

namespace Window.Recover

private theorem expect_indicator {Ω : Type*} (S : Finset Ω) (P : Ω → Prop)
    [DecidablePred P] : expectation S (fun X => if P X then 1 else 0) = density S P := by
  unfold expectation density
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

private theorem expect_le_of_pointwise {Ω : Type*} (S : Finset Ω) (F G : Ω → ℝ)
    (h : ∀ x ∈ S, F x ≤ G x) : expectation S F ≤ expectation S G :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem lowerRamp_indicator_bounds {t δ x : ℝ} (hδ : 0 < δ) :
    (if x ≤ t then (1 : ℝ) else 0) ≤ lowerRamp t δ x ∧
      lowerRamp t δ x ≤ if x ≤ t+δ then 1 else 0 := by
  unfold lowerRamp
  constructor
  · by_cases h : x ≤ t
    · rw [ite_eq_left h,min_eq_left ((le_div_iff₀ hδ).mpr (by linarith only [h]))]
      exact le_max_right _ _
    · rw [ite_eq_right h]
      exact le_max_left _ _
  · by_cases h : x ≤ t+δ
    · rw [ite_eq_left h]
      exact max_le (by norm_num) (min_le_left _ _)
    · rw [ite_eq_right h,min_eq_right ((div_le_one hδ).mpr (by linarith only [not_le.mp h,hδ]))]
      exact max_le le_rfl (div_nonpos_of_nonpos_of_nonneg (by linarith only [not_le.mp h]) hδ.le)

set_option maxHeartbeats 1150000 in
/-- Uniform threshold transfer between the selected rank and rank zero,
with the threshold smoothed over the allowed error. -/
theorem rank_ramp_comparison {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (k l : ℕ) (hkl : k+l=a.d) (hK : b.K ≤ a.d)
    (hk : k ≤ b.m) (hKm : b.K ≤ b.m) (hl : l ≤ b.N) (hgN : b.g ≤ b.N)
    (φ : Fin b.m → ℝ) (ψ : Fin b.N → ℝ) (hφ : ∀ i, 0 ≤ φ i) (hψ : ∀ i, 0 ≤ ψ i)
    (Y : Row a.n → ℝ) (c : ℝ)
    (hY : ∀ A B, Y (splitRow hm A B) = (∑ x ∈ B, ψ x)-(∑ x ∈ A, φ x)+c)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    density (b.rank ((k : ℤ)-b.K)) (fun X => Y X ≤ t) ≤
      density (b.rank 0) (fun X => Y X ≤ t+δ) +
      |(k : ℝ)-b.K| *(1/δ)*((∑ x, φ x)/b.m+(∑ x, ψ x)/b.N) := by
  let Q (X : Row a.n) := lowerRamp t δ (Y X)
  let A := b.rank ((k : ℤ)-b.K)
  let B := b.rank 0
  have h₁ : density A (fun X => Y X ≤ t) ≤ expectation A Q := by
    rw [← expect_indicator]
    exact expect_le_of_pointwise _ _ _ (fun X _ => (lowerRamp_indicator_bounds hδ (x := Y X)).1)
  have h₂ : expectation B Q ≤ density B (fun X => Y X ≤ t+δ) := by
    rw [← expect_indicator]
    exact expect_le_of_pointwise _ _ _ (fun X _ => (lowerRamp_indicator_bounds hδ (x := Y X)).2)
  have h := rank_lipschitz_transfer b hm k l hkl hK hk hKm hl hgN φ ψ hφ hψ Y c hY
    (lowerRamp t δ) (1/δ) (one_div_nonneg.mpr hδ.le) (lowerRamp_lipschitz hδ)
  change |expectation A Q-expectation B Q| ≤ _ at h
  change density A _ ≤ density B _+_
  linarith only [h₁,h₂,(le_abs_self _).trans h]

end Window.Recover
