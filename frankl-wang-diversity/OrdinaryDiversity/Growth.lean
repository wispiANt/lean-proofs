module

public import OrdinaryDiversity.Caps

@[expose] public section

open Finset
namespace FranklWang

/-- Scalar minimization in the two-level growth bound. R is the
nonnegative square root used in the rate and Y is the tail penalty. -/
theorem growth_minimum {b τ C Y R : ℝ} (hb0 : 0 ≤ b*(1-b)) (hc : 0 ≤ C) (hr : 0 ≤ R)
    (hy : Y^2 ≤ C*b*(1-b)) (he : R^2 = (τ-1)^2+C) :
    1+τ-R ≤ 2*(1+(τ-1)*b-Y) := by
  have eq : (1-2*b)^2+4*b*(1-b) = 1 := by ring
  have h : ((τ-1)*(1-2*b)+2*Y)^2 ≤ R^2 := by
    by_cases hb : 0 < b*(1-b)
    · apply le_of_mul_le_mul_right _ hb
      have h₁ := mul_le_mul_of_nonneg_right hy (show 0 ≤ (1 : ℝ) by exact zero_le_one)
      have h₂ := congrArg (fun z : ℝ => z*(b*(1-b))) he
      linarith only [h₁,h₂,sq_nonneg ((τ-1)*2*b*(1-b)-Y*(1-2*b))]
    have e : C*b*(1-b) ≤ 0 := by rw [mul_assoc]; exact mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_gt hb)
    have hy0 : Y = 0 := by nlinarith
    rw [hy0]
    nlinarith [congrArg (fun z : ℝ => z*(τ-1)^2) (show (1-2*b)^2 = 1 by linarith)]
  nlinarith

/-- Use the weighted point-extension identity before dividing by the
upper bin endpoint. This also works when the true density equals L. -/
theorem growth_step {ι : Type} {s : Finset ι} {w x : ι → ℝ}
    {a L hi n t δ G G' H H' : ℝ}
    (ha : 0 < a) (hl : 0 ≤ L) (hah : a ≤ hi) (hh : L < hi)
    (hn : 1 < n) (ht : 0 ≤ t) (ht' : t ≤ n-1)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hw : ∀ i ∈ s, w i ≤ a-L)
    (sumx : ∑ i ∈ s, x i = n*δ)
    (identity : (n-1)*(∑ i ∈ s, w i*x i) = a*(t*H+(n-t-1)*H'))
    (hg : G ≤ H) (hg' : G' ≤ H') :
    (t*G+(n-t-1)*G')/((n-1)*n*(1-L/hi)) ≤ δ := by
  have hhi := ha.trans_le hah
  have hp : 0 < n := by linarith
  have hp' : 0 < n-1 := by linarith
  have hq : 0 < 1-L/hi := sub_pos.mpr ((div_lt_one hhi).mpr hh)
  have hweight : a-L ≤ a*(1-L/hi) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hah hl]
  have hsum : ∑ i ∈ s, w i*x i ≤ a*(1-L/hi)*(n*δ) := by
    rw [← sumx,mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ((hw i hi).trans hweight) (hx i hi)
  rw [div_le_iff₀ (by positivity : 0 < (n-1)*n*(1-L/hi))]
  apply le_of_mul_le_mul_left _ ha
  have hle := mul_le_mul_of_nonneg_left hsum hp'.le
  rw [identity] at hle
  have hstep := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hg ht)
    (mul_le_mul_of_nonneg_left hg' (show 0 ≤ n-t-1 by linarith))) ha.le
  linarith only [hstep,hle]

end FranklWang
