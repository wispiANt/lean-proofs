module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! The share function `x^τ / (x^τ + L^(1-τ) (1-x)^τ)` and its slope on both sides of `1/(L+1)`. -/
open Set Finset
namespace Critical
noncomputable section
variable {L τ x y : ℝ}

def share (L τ x : ℝ) : ℝ := x^τ / (x^τ + L^(1-τ) * (1-x)^τ)

/-- Power mean: `∑ x^τ ≤ L^(1-τ) (∑ x)^τ` for `L` terms. -/
theorem power_mean {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) (hL : (s.card : ℝ) = L)
    (hL0 : 0 < L) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : ∑ i ∈ s, x i^τ ≤ L^(1-τ) * (∑ i ∈ s, x i)^τ := by
  have h := (Real.concaveOn_rpow h0 h1).le_map_sum (t := s) (w := fun _ => 1/L) (p := x)
    (fun _ _ => by positivity) (by rw [sum_const, nsmul_eq_mul, hL]; field_simp) hx
  simp only [smul_eq_mul, ← mul_sum] at h
  rw [Real.mul_rpow (by positivity) (sum_nonneg hx), one_div, Real.inv_rpow hL0.le, inv_mul_le_iff₀ hL0] at h
  refine h.trans_eq ?_
  rw [Real.rpow_sub hL0, Real.rpow_one]; ring

theorem share_deriv (hL : 0 < L) (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt (share L τ) (τ * (share L τ x * (1 - share L τ x)) / (x*(1-x))) x := by
  have hy : 0 < 1-x := by linarith
  have p1 := Real.rpow_pos_of_pos h0 τ
  have p2 := Real.rpow_pos_of_pos hy τ
  have p3 := Real.rpow_pos_of_pos hL (1-τ)
  have d1 := Real.hasDerivAt_rpow_const (p := τ) (.inl h0.ne')
  have d2 := (((hasDerivAt_id x).const_sub 1).rpow_const (p := τ) (.inl hy.ne')).const_mul (L^(1-τ))
  refine (d1.div (d1.add d2) (show x^τ + L^(1-τ)*(1-x)^τ ≠ 0 by positivity)).congr_deriv ?_
  simp only [id, share, Pi.add_apply]
  rw [Real.rpow_sub_one h0.ne', Real.rpow_sub_one hy.ne']
  field_simp
  ring

theorem share_low (hL : 1 ≤ L) (h1 : τ ≤ 1) (h0' : 0 ≤ τ) (h0 : 0 < x) (hx : (L+1)*x ≤ 1) :
    x ≤ share L τ x ∧ share L τ x ≤ 1/2 := by
  have hy : 0 < 1-x := by nlinarith
  have hL0 : 0 < L := by linarith
  have hle : L*x ≤ 1-x := by linarith
  have p1 := Real.rpow_pos_of_pos h0 τ
  have p2 := Real.rpow_pos_of_pos hy τ
  have p3 := Real.rpow_pos_of_pos hL0 (1-τ)
  have e1 : (L*x)^(1-τ) ≤ (1-x)^(1-τ) := Real.rpow_le_rpow (by positivity) hle (by linarith)
  have e2 : (L*x)^τ ≤ (1-x)^τ := Real.rpow_le_rpow (by positivity) hle h0'
  rw [Real.mul_rpow hL0.le h0.le] at e1 e2
  have f1 : x^(1-τ) * x^τ = x := by rw [← Real.rpow_add h0]; simp
  have f2 : (1-x)^(1-τ) * (1-x)^τ = 1-x := by rw [← Real.rpow_add hy]; simp
  have f3 : L^(1-τ) * L^τ = L := by rw [← Real.rpow_add hL0]; simp
  unfold share
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have : x * (L^(1-τ) * (1-x)^τ) ≤ x^τ * (1-x) := by
      calc _ = (L^(1-τ) * x^(1-τ)) * (x^τ * (1-x)^τ) := by nth_rw 1 [← f1]; ring
        _ ≤ (1-x)^(1-τ) * (x^τ * (1-x)^τ) := by gcongr
        _ = x^τ * ((1-x)^(1-τ) * (1-x)^τ) := by ring
        _ = _ := by rw [f2]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have : L * x^τ ≤ L^(1-τ) * (1-x)^τ := by
      calc _ = L^(1-τ) * (L^τ * x^τ) := by rw [← mul_assoc, f3]
        _ ≤ _ := by gcongr
    nlinarith

theorem share_high (hL : 1 ≤ L) (h1 : τ ≤ 1) (h0 : 0 < x) (hx : 1 ≤ (L+1)*x) (hx1 : x < 1) :
    share L τ x ≤ x := by
  have hy : 0 < 1-x := by linarith
  have hL0 : 0 < L := by linarith
  have hle : 1-x ≤ L*x := by linarith
  have p1 := Real.rpow_pos_of_pos h0 τ
  have p2 := Real.rpow_pos_of_pos hy τ
  have p3 := Real.rpow_pos_of_pos hL0 (1-τ)
  have e1 : (1-x)^(1-τ) ≤ (L*x)^(1-τ) := Real.rpow_le_rpow hy.le hle (by linarith)
  rw [Real.mul_rpow hL0.le h0.le] at e1
  have f1 : x^(1-τ) * x^τ = x := by rw [← Real.rpow_add h0]; simp
  have f2 : (1-x)^(1-τ) * (1-x)^τ = 1-x := by rw [← Real.rpow_add hy]; simp
  unfold share
  rw [div_le_iff₀ (by positivity)]
  have : x^τ * (1-x) ≤ x * (L^(1-τ) * (1-x)^τ) := by
    calc _ = x^τ * ((1-x)^(1-τ) * (1-x)^τ) := by rw [f2]
      _ = (1-x)^(1-τ) * (x^τ * (1-x)^τ) := by ring
      _ ≤ (L^(1-τ) * x^(1-τ)) * (x^τ * (1-x)^τ) := by gcongr
      _ = L^(1-τ) * (x^(1-τ)*x^τ) * (1-x)^τ := by ring
      _ = _ := by rw [f1]; ring
  linarith

theorem share_rise (hL : 1 ≤ L) (h1 : τ ≤ 1) (h0 : 0 ≤ τ) (hx : 0 < x) (hxy : x ≤ y) (hy : (L+1)*y ≤ 1) :
    τ*(y-x) ≤ share L τ y - share L τ x := by
  have lt1 {v : ℝ} (hv : v ∈ Icc x y) : 0 < v ∧ v < 1 ∧ (L+1)*v ≤ 1 := by
    have := hx.trans_le hv.1
    exact ⟨this,by nlinarith [hv.2],by nlinarith [hv.2]⟩
  have d (v : ℝ) (hv : v ∈ Icc x y) := (share_deriv (τ := τ) (by linarith : 0 < L) (lt1 hv).1 (lt1 hv).2.1).sub
    ((hasDerivAt_id v).const_mul τ)
  have m : MonotoneOn (fun v => share L τ v - τ*v) (Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun v hv => (d v hv).continuousAt.continuousWithinAt)
      (fun v hv => (d v (interior_subset hv)).differentiableAt.differentiableWithinAt) fun v hv => ?_
    obtain ⟨a1,a2,a3⟩ := lt1 (interior_subset hv)
    refine le_of_le_of_eq ?_ (d v (interior_subset hv)).deriv.symm
    obtain ⟨b1,b2⟩ := share_low hL h1 h0 a1 a3
    have a4 : 0 < v*(1-v) := mul_pos a1 (by linarith)
    rw [mul_one, sub_nonneg, le_div_iff₀ a4]
    exact mul_le_mul_of_nonneg_left (by nlinarith) h0
  have := m (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  simp only at this
  linarith

theorem share_fall (hL : 1 ≤ L) (h1 : τ ≤ 1) (h0 : 0 ≤ τ) (hx : 1 ≤ (L+1)*x) (hxy : x ≤ y) (hy : y ≤ 8/9) :
    share L τ y - share L τ x ≤ 8/3*τ*(y-x) := by
  have lt1 {v : ℝ} (hv : v ∈ Icc x y) : 0 < v ∧ v < 1 ∧ 1 ≤ (L+1)*v := by
    have h2 : 1 ≤ (L+1)*v := by nlinarith [hv.1]
    exact ⟨by by_contra! h; nlinarith,by linarith [hv.2],h2⟩
  have d (v : ℝ) (hv : v ∈ Icc x y) := ((hasDerivAt_id v).const_mul (8/3*τ)).sub
    (share_deriv (τ := τ) (by linarith : 0 < L) (lt1 hv).1 (lt1 hv).2.1)
  have m : MonotoneOn (fun v => 8/3*τ*v - share L τ v) (Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun v hv => (d v hv).continuousAt.continuousWithinAt)
      (fun v hv => (d v (interior_subset hv)).differentiableAt.differentiableWithinAt) fun v hv => ?_
    obtain ⟨a1,a2,a3⟩ := lt1 (interior_subset hv)
    refine le_of_le_of_eq ?_ (d v (interior_subset hv)).deriv.symm
    have b1 := share_high hL h1 a1 a3 a2
    have a4 : 0 < v*(1-v) := mul_pos a1 (by linarith)
    have v9 : v ≤ 8/9 := (interior_subset hv).2.trans hy
    rw [mul_one, sub_nonneg, div_le_iff₀ a4]
    have : share L τ v * (1 - share L τ v) ≤ 8/3*(v*(1-v)) := by
      rcases le_total v (1/2) with hv2 | hv2
      · nlinarith
      · nlinarith [sq_nonneg (share L τ v - 1/2)]
    calc _ ≤ τ*(8/3*(v*(1-v))) := mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring
  have := m (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  simp only at this
  linarith
end
end Critical
