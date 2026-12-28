module

public import Joined.Long.CutoffChoice
public import Joined.Long.Reclip

@[expose] public section

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowLong

/-- The data of the first stop at one index. -/
structure IndexTrial where
  a : Parameters
  b : Split a
  hm : b.m ≤ a.n
  coeff : Fin a.n → ℝ
  M : ℕ
  L : ℕ
  first : PrivateRankTests b M (L : ℤ)
  v : Fin first.count
  second : PrivateRankTests b M (L : ℤ)
  v' : Fin second.count
  weight : ℝ → ℝ

/-- The finite conditions at one index. `B S` bounds the moments of order eight of the two cutoffs,
`η` the gain and `e` the relative error of the linear projection of the first cutoff. -/
structure IndexTrial.Fits (X : IndexTrial) (S R B C c₁ η e : ℝ) : Prop where
  first_valid : X.first.Valid
  second_valid : X.second.Valid
  single : ∀ w, w = X.v
  centered : CenteredOnParts X.b X.coeff
  outside : c₁ * (X.b.K : ℝ) ≤ X.b.g
  room_in : 9 * X.b.K ≤ X.b.m
  room_out : 9 * X.b.g ≤ X.b.N
  rate_in : (X.a.r : ℝ) * (X.b.K / X.b.m) ∈ Set.Icc (1/2 : ℝ) 2
  rate_out : (X.a.r : ℝ) * (X.b.g / X.b.N) ∈ Set.Icc (1/2 : ℝ) 2
  free_in : |(X.b.m : ℝ) - X.a.r * X.b.K| ≤ X.a.r * (C * X.b.P)
  free_out : |(X.b.N : ℝ) - X.a.r * X.b.g| ≤ X.a.r * (C * X.b.P * X.b.g / X.b.K)
  clip : X.L ≤ X.M
  clip_K : 6 * (X.M + 1) ≤ X.b.K
  clip_g : 6 * (X.M + 1) ≤ X.b.g
  range : ⌈3*R⌉₊ ≤ X.L
  coeff_le : ∀ x, |X.coeff x| ≤ C
  energy : ∑ x, (X.coeff x)^2 ≤ C * (X.a.r : ℝ) * S^2
  first_moment : 𝔼 o, (X.first.cutoff o X.v : ℝ)^8 ≤ (B * S)^8
  second_moment : 𝔼 o, (X.second.cutoff o X.v' : ℝ)^8 ≤ (B * S)^8
  linear : ∃ base : ℝ, 𝔼 o : ChainOrders X.b, ((X.first.cutoff o X.v : ℝ) - base -
    score X.coeff ((chainOfOrders o).row 0))^2 ≤ e * S^2
  gain : trialGain X.b X.first X.v X.hm X.coeff X.b.P X.weight
    (fun l A => l < -(X.M : ℤ) ∨ (l ≤ X.L ∧ X.second.test X.v' l A = true)) ⌈3*R⌉₊ ≤ η

/-- A clipped integer: its size, its distance and where it does not change. -/
theorem clamp_facts (T : ℤ) (H : ℕ) : let V := max (-(H : ℤ)) (min T H)
    |V| ≤ (H : ℤ) ∧ |V| ≤ |T| ∧ (|T| ≤ (H : ℤ) → V = T) ∧ |V - T| ≤ |T| := by
  intro V
  refine ⟨?_, ?_, fun h => ?_, ?_⟩
  · rw [abs_le]; omega
  · rcases abs_cases T with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, abs_le] <;> omega
  · have := abs_le.mp h; omega
  · rcases abs_cases T with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, abs_le] <;> omega

/-- Outside the clip the stop is large, so its moments pay for the clipping. -/
theorem escape_large {R : ℝ} (hR : 0 < R) {T : ℤ} (h : ¬ |T| ≤ (⌊R/2⌋₊ : ℤ)) :
    1 ≤ (2 / R)^2 * (T : ℝ)^2 := by
  have h1 : (⌊R/2⌋₊ : ℤ) + 1 ≤ |T| := by omega
  have h2 : R / 2 ≤ |(T : ℝ)| := by
    have h3 : ((⌊R/2⌋₊ : ℝ) + 1) ≤ |(T : ℝ)| := by exact_mod_cast h1
    exact (Nat.lt_floor_add_one (R/2)).le.trans h3
  rw [← mul_pow, ← sq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 / R)]
  refine one_le_pow₀ ?_
  calc (1:ℝ) = 2 / R * (R / 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

section moments
variable {Ω : Type*} [Fintype Ω] (T : Ω → ℤ) {R M : ℝ} (hR : 0 < R)
  (hM : 𝔼 o, (T o : ℝ)^8 ≤ M)
include hR hM

theorem escape_mean : (𝔼 o, if |T o| ≤ (⌊R/2⌋₊ : ℤ) then (0:ℝ) else 1) ≤ (2 / R)^8 * M := by
  refine le_trans (expect_le_expect fun o _ => ?_) ((mul_expect _ _ _).symm.le.trans
    (mul_le_mul_of_nonneg_left hM (by positivity)))
  split_ifs with h
  · positivity
  · have h1 := one_le_pow₀ (escape_large hR h) (n := 4)
    calc (1:ℝ) ≤ _ := h1
      _ = _ := by ring

theorem clamp_mean : (𝔼 o, ((max (-(⌊R/2⌋₊ : ℤ)) (min (T o) ⌊R/2⌋₊) : ℤ) - (T o : ℝ))^2) ≤
    (2 / R)^6 * M := by
  refine le_trans (expect_le_expect fun o _ => ?_) ((mul_expect _ _ _).symm.le.trans
    (mul_le_mul_of_nonneg_left hM (by positivity)))
  obtain ⟨-, -, h3, h4⟩ := clamp_facts (T o) ⌊R/2⌋₊
  by_cases h : |T o| ≤ (⌊R/2⌋₊ : ℤ)
  · rw [h3 h, sub_self, zero_pow two_ne_zero]; positivity
  · have h1 := one_le_pow₀ (escape_large hR h) (n := 3)
    have h5 : ((max (-(⌊R/2⌋₊ : ℤ)) (min (T o) ⌊R/2⌋₊) : ℤ) - (T o : ℝ))^2 ≤ (T o : ℝ)^2 := by
      refine sq_le_sq.mpr ?_
      exact_mod_cast h4
    calc _ ≤ (T o : ℝ)^2 * 1 := by rw [mul_one]; exact h5
      _ ≤ (T o : ℝ)^2 * ((2 / R)^2 * (T o : ℝ)^2)^3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = _ := by ring

end moments

/-- The imbalance for sizes up to `r E` inside and `r E g/K` outside. -/
theorem imbalance_le_scaled {a : Parameters} (b : Split a) {r E : ℝ} (hr : 2 ≤ r) (hE : 0 ≤ E)
    (hK : 0 < b.K) (hg : 0 < b.g) (hm : 9 * b.K ≤ b.m) (hN : 9 * b.g ≤ b.N)
    (h1 : |(b.m : ℝ) - r * b.K| ≤ r * E) (h2 : |(b.N : ℝ) - r * b.g| ≤ r * (E * b.g / b.K)) :
    imbalance b ≤ E / b.K := by
  have hK' : (0:ℝ) < b.K := by exact_mod_cast hK
  have hg' : (0:ℝ) < b.g := by exact_mod_cast hg
  have q1 := fraction_near (by linarith) hK' (by exact_mod_cast hm) h1
  have q2 := fraction_near (by linarith) hg' (by exact_mod_cast hN) h2
  have hr1 : 0 < r - 1 := by linarith
  have e1 : r * E / (8 * b.K * (r - 1)) ≤ E / b.K / 2 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (mul_nonneg hE hK'.le) (show 0 ≤ 6 * r - 8 by linarith)]
  have e2 : r * (E * b.g / b.K) / (8 * b.g * (r - 1)) = r * E / (8 * b.K * (r - 1)) := by
    field_simp
  rw [e2] at q2
  have h := abs_sub_le ((b.K : ℝ) / ((b.m : ℝ) - b.K)) (1 / (r - 1)) (b.g / ((b.N : ℝ) - b.g))
  rw [abs_sub_comm (1 / (r - 1))] at h
  unfold imbalance
  linarith

/-- The balance condition from the sizes of the tree. -/
theorem balance_of_scales {D : CutoffExperiment} {c₁ C : ℝ} {S R : ℕ → ℝ} (hD : D.Valid c₁)
    (hc₁ : 0 < c₁) (hC : 0 ≤ C) (hrate : Rates S R fun i => ((D.b i).K : ℝ))
    (hr : ∀ᶠ i in atTop, 2 ≤ (D.a i).r)
    (hfree : ∀ᶠ i in atTop, |((D.b i).m : ℝ) - (D.a i).r * (D.b i).K| ≤ (D.a i).r * (C * (D.b i).P) ∧
      |((D.b i).N : ℝ) - (D.a i).r * (D.b i).g| ≤
        (D.a i).r * (C * (D.b i).P * (D.b i).g / (D.b i).K)) :
    Tendsto (fun i => R i * S i / (D.b i).P * imbalance (D.b i)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun i => C * ((R i)^2 / (D.b i).K)) atTop (𝓝 0) := by
    simpa using hrate.square.const_mul C
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hrate.one_le] with i h
    have h1 : 0 ≤ R i * S i := mul_nonneg (by linarith [h.1, h.2]) (by linarith [h.1])
    exact mul_nonneg (div_nonneg h1 (Real.sqrt_nonneg _)) (abs_nonneg _)
  filter_upwards [hrate.one_le, hD.size, hr, hfree, hD.central.eventually_ge_atTop 1]
    with i hSR hs hr hf hK
  have hK0 : (0:ℝ) < (D.b i).K := by linarith
  have hg0 : (0:ℝ) < (D.b i).g := (mul_pos hc₁ hK0).trans_le hs.2.1
  have hP0 : 0 < (D.b i).P := Real.sqrt_pos.mpr hK0
  have h1 := imbalance_le_scaled (D.b i) (r := (D.a i).r) (by exact_mod_cast hr)
    (mul_nonneg hC hP0.le) (by exact_mod_cast hK0) (by exact_mod_cast hg0) hs.2.2.1 hs.2.2.2 hf.1 hf.2
  have h4 : 0 ≤ R i * S i := mul_nonneg (by linarith [hSR.1, hSR.2]) (by linarith [hSR.1])
  calc _ ≤ R i * S i / (D.b i).P * (C * (D.b i).P / (D.b i).K) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg h4 hP0.le)
    _ = C * (R i * S i / (D.b i).K) := by field_simp
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hK0.le) hC
      nlinarith only [hSR.1, hSR.2]

end WindowLong
