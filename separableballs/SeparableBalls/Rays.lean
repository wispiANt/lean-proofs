module

public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module

@[expose] public section
noncomputable section
namespace SeparableBalls

/-- Translating a nonnegative interval to the right increases its power increment. -/
private theorem power_shift (m : ℕ) {s r z : ℝ} (hs : 0 ≤ s) (hr : s ≤ r) (hz : 0 ≤ z) :
    r^m - s^m ≤ (r+z)^m - (s+z)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ := mul_le_mul_of_nonneg_right ih (hs.trans hr)
    have h₂ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hs (le_add_of_nonneg_right hz) m) (sub_nonneg.mpr hr)
    have h₃ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (add_nonneg hs hz) (add_le_add_left hr z) m) hz
    simp only [pow_succ]
    linarith only [h₁, h₂, h₃]

private theorem ray_gain (m : ℕ) {a c g s : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c)
    (hcg : c ≤ g) (hs : 0 ≤ s) (hca : c + (1 - s) ≤ a) :
    (max s (g - (a-1)))^m - s^m ≤ g^m - c^m := by
  rcases le_total (g - (a-1)) s with h | h
  · rw [max_eq_left h, sub_self]
    exact sub_nonneg.mpr (pow_le_pow_left₀ hc hcg m)
  rw [max_eq_right h]
  have h₁ := power_shift m hs h (sub_nonneg.mpr ha)
  rw [sub_add_cancel] at h₁
  exact h₁.trans (sub_le_sub_left (pow_le_pow_left₀ hc (by linarith) m) _)

/-- Compare the power gains on two rays by removing the excess base radii. -/
theorem pair : ∀ {m : ℕ} {a b c d g h s w : ℝ}, 1 ≤ a → 1 ≤ b → 0 ≤ c → 0 ≤ d →
    c ≤ g → d ≤ h → 0 ≤ s → s ≤ 1 → 0 ≤ w → w ≤ 1 →
    c + (1 - s) ≤ a → d + (1 - s) ≤ b →
    (1-w)*a + w*b ≤ g → (1-w)*b + w*a ≤ h →
    c^m + d^m + 2 ≤ g^m + h^m + 2*s^m := by
  intro m a b c d g h s w ha hb hc hd hcg hdh hs _ _ _ hca hdb hg hh
  let x := max s (g - (a-1))
  let y := max s (h - (b-1))
  have hx : 0 ≤ x := hs.trans (le_max_left _ _)
  have hy : 0 ≤ y := hs.trans (le_max_left _ _)
  have hxy : 1 ≤ (1/2:ℝ)*x + (1/2:ℝ)*y := by
    linarith only [hg, hh, show g - (a-1) ≤ x from le_max_right _ _,
      show h - (b-1) ≤ y from le_max_right _ _]
  have hmid := (convexOn_pow (𝕜 := ℝ) m).2 (show x ∈ Set.Ici 0 from hx)
    (show y ∈ Set.Ici 0 from hy) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hpow := (pow_le_pow_left₀ zero_le_one hxy m).trans hmid
  rw [one_pow] at hpow
  have h₁ : x^m - s^m ≤ g^m - c^m := ray_gain m ha hc hcg hs hca
  have h₂ : y^m - s^m ≤ h^m - d^m := ray_gain m hb hd hdh hs hdb
  linarith only [hpow, h₁, h₂]

theorem interpolate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) {p q e v : E} {D t a b : ℝ}
    (hq : q = p + D • e) (hD : 2 ≤ D) (ht : 0 < t) (ht' : t < 1)
    (ha : p + a • v ∈ K) (hb : q + b • v ∈ K) :
    p + t • e + ((1-t/D)*a + (t/D)*b) • v ∈ K := by
  have hD' : 0 < D := by linarith
  have hw : t / D ≤ 1 := (div_le_one hD').mpr (by linarith)
  have h := hK ha hb (sub_nonneg.mpr hw) (div_nonneg ht.le hD'.le) (sub_add_cancel _ _)
  rw [hq] at h
  convert h using 1
  linear_combination (norm := module) -(div_mul_cancel₀ t hD'.ne') • e

end SeparableBalls
