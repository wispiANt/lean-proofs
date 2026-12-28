module

public import Joined.Recover.GaussianBridgeProduct
public import Joined.Recover.LogWidthWitness

@[expose] public section

open Diffuse

namespace Window.Recover

theorem prefixVec_inner_nonneg {n j m : ℕ} (hn : 0 < n) (hj : j ≤ n) (hm : m ≤ n) :
    0 ≤ inner ℝ (prefixVec n j) (prefixVec n m) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_total j m with h | h
  · rw [prefixVec_covariance hn h hm]
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ((div_le_one hn').mpr (by exact_mod_cast hm)))
  · rw [real_inner_comm,prefixVec_covariance hn h hj]
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ((div_le_one hn').mpr (by exact_mod_cast hj)))

theorem log_width_carrier_anti (a : Parameters) (D : Family a.n) {σ : ℝ}
    (hσ : 0 ≤ σ) (error : ℕ → ℝ) {m : ℕ} (hm : 0 < m) (hmn : m < a.n) :
    ∀ {t s : ℝ}, t ≤ s → ∀ v : bridgeOrthogonal (unitPrefix a.n m),
      bridgeCombine (unitPrefix a.n m) (s,v) ∈ logWidthCarrier a D σ error →
      bridgeCombine (unitPrefix a.n m) (t,v) ∈ logWidthCarrier a D σ error := by
  intro t s h v hg
  obtain ⟨X,hX,hCuts⟩ := hg
  refine ⟨X,hX,?_⟩
  intro j hj
  have hG : 0 ≤ inner ℝ (prefixVec a.n j) (unitPrefix a.n m) := by
    rw [unitPrefix,real_inner_smul_right]
    exact mul_nonneg (by positivity) (prefixVec_inner_nonneg (hm.trans hmn) hj hmn.le)
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hG) hσ
  have hc := hCuts j hj
  simp only [bridgeCombine,inner_add_right,real_inner_smul_right] at hc ⊢
  linarith only [he,hc]

end Window.Recover
