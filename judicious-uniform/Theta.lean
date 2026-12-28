module

public import Envelope

@[expose] public section

open Set
noncomputable section
namespace TwoColours

/-- In the increasing step of the sequence (k+2)t^k, use Bernoulli
to control its size. This avoids optimizing a different polynomial
for every k. -/
lemma theta_bound {t c : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (hc : 1 ≤ c)
    (hc' : 1 ≤ 3*(1-t)*c) (k : ℕ) :
    ((k:ℝ)+2)*t^k ≤ 2*c := by
  have h0 := ht.1
  have hx := sub_pos.mpr ht.2
  induction k with
  | zero => simp; linarith
  | succ k ih =>
    rw [Nat.cast_succ,pow_succ]
    by_cases h : ((k:ℝ)+1+2)*t ≤ k+2
    · exact le_trans (le_of_eq (by ring :
        ((k:ℝ)+1+2)*(t^k*t) = ((k:ℝ)+1+2)*t*t^k))
        ((mul_le_mul_of_nonneg_right h (pow_nonneg h0 k)).trans ih)
    have h' := lt_of_not_ge h
    apply (mul_le_mul_iff_right₀ (show 0 < 3*(1-t) by positivity)).mp
    refine le_trans ?_ (show (2:ℝ) ≤ 3*(1-t)*(2*c) by linarith)
    by_cases hk : k = 0
    · subst k; norm_num at h' ⊢
      nlinarith
    have hn : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have h1 := one_add_mul_le_pow (show -2 ≤ 1-t by linarith) (k+1)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg h0 (k+1))
    rw [← mul_pow,Nat.cast_succ] at h2
    have h3 := h2.trans (pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg (1-t)]))
    rw [pow_succ] at h3
    have h4 : 3*(1-t)*((k:ℝ)+1+2) ≤ 2*(1+(k+1)*(1-t)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hn) hx.le]
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h4 (by positivity)).trans (by linarith)

end TwoColours
