module

public import Nikiforov.Resolvent
public import Nikiforov.HighTransfer

public section
open Complex Finset
namespace Nikiforov.Balanced

theorem sector {ι : Type*} (s : Finset ι) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) :
    let S := ∑ i ∈ s, (u i : ℂ)/(I+u i)
    0 ≤ S.re ∧ S.im ≤ 0 ∧ S.re ≤ S.re^2+S.im^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    dsimp only at ih ⊢
    rw [sum_insert ha]
    let w := (u a : ℂ)/(I+u a)
    have hd : 0 < u a*u a+1 := by nlinarith [sq_nonneg (u a)]
    have hw : 0 ≤ w.re ∧ w.im ≤ 0 ∧ w.re = w.re^2+w.im^2 := by
      simp [w,div_re,div_im,normSq_apply]
      refine ⟨div_nonneg (mul_self_nonneg _) hd.le, ?_, ?_⟩
      · exact div_nonneg (hu a) hd.le
      field_simp
    change 0 ≤ (w+_).re ∧ _
    simp only [add_re,add_im]
    obtain ⟨h₁,h₂,h₃⟩ := ih
    exact ⟨add_nonneg hw.1 h₁, add_nonpos hw.2.1 h₂, by
      nlinarith only [hw.2.2, h₃, mul_nonneg hw.1 h₁, mul_nonneg_of_nonpos_of_nonpos hw.2.1 h₂]⟩

set_option maxHeartbeats 1000000 in
theorem ratio_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (S : ℂ)
    (ha : 0 ≤ S.re) (hb : S.im ≤ 0) (hab : S.re ≤ S.re^2+S.im^2) :
    0 < normSq (Z x y S) ∧ ((1+S)/Z x y S).re < 1 := by
  have h := determinant_margin (mul_pos hx hy) (add_nonneg hx.le hy.le)
    (by nlinarith [sq_nonneg (x-y)] : 4*(x*y) ≤ (x+y)^2) ha (neg_nonneg.mpr hb)
    (by simpa using hab : S.re ≤ S.re^2+(-S.im)^2)
  have he : 0 < normSq (Z x y S) - ((1+S).re*(Z x y S).re+(1+S).im*(Z x y S).im) := by
    convert h using 1
    simp [Z,normSq_apply]
    ring
  have hn : Z x y S ≠ 0 := by
    intro h0
    simp [h0] at he
  have hp := normSq_pos.mpr hn
  refine ⟨hp, ?_⟩
  rw [div_re, ← add_div, div_lt_iff₀ hp]
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (z : ι → ℝ) (r : ℝ)

theorem correction_re (a : ι) :
    (correction z r a).re = ∑ i,
      (vec z i a ^ 2 * (lam z i/r)^2 / (1+(lam z i/r)^2)) / (z a/r) := by
  have h0 := power_entry z 0 a a
  simp only [pow_zero, mul_one, Matrix.one_apply, ite_true] at h0
  conv_lhs => rw [correction, div_ofReal_re, sub_re, one_re, h0, I_mul_re, resolvent, im_sum,
      sub_neg_eq_add, ← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro i _
  simp [div_im, normSq_apply]
  have hd : 0 < lam z i / r * (lam z i / r) + 1 := by nlinarith [sq_nonneg (lam z i/r)]
  congr 1
  generalize lam z i / r = t at *
  rw [← sq, add_comm (1:ℝ)] at *; field_simp; ring

theorem correction_sum (a b : ι) (hr : 0 < r) (hy : 0 < z b) (h : z b < z a) :
    ((correction z r b).re - (correction z r a).re)/(z a/r-z b/r) =
      ∑ i, W z a b i * (r^2 / (r^2+lam z i^2)) := by
  rw [correction_re, correction_re, ← sum_sub_distrib, sum_div]
  apply sum_congr rfl
  intro i _
  have hx := hy.trans h
  have hd := sub_pos.mpr h
  have hl : 0 < r^2 + lam z i^2 := by positivity
  rw [← sub_div, W, weight, div_pow,
    show 1 + lam z i^2 / r^2 = (r^2+lam z i^2)/r^2 by field_simp]
  field_simp

theorem resolvent_pos (hz : ∀ i, 0 ≤ z i) (a b : ι) (hr : 0 < r)
    (hy : 0 < z b) (h : z b < z a) :
    0 < ∑ i, W z a b i * lam z i^2 / (r^2+lam z i^2) := by
  have hne : a ≠ b := by rintro rfl; exact lt_irrefl _ h
  have hx := div_pos (hy.trans h) hr
  have hy' := div_pos hy hr
  have hd := sub_pos.mpr (div_lt_div_of_pos_right h hr)
  obtain ⟨ha,hb,hab⟩ := sector ((univ.erase a).erase b) (fun i => z i/r)
    (fun i => div_nonneg (hz i) hr.le)
  obtain ⟨hn,hh⟩ := ratio_lt hx hy' (rest z r a b) ha hb hab
  have he : (1+rest z r a b) / Z (z a/r) (z b/r) (rest z r a b) =
      (correction z r b - correction z r a) / ((z a/r-z b/r : ℝ) : ℂ) := by
    rw [div_eq_div_iff (normSq_pos.mp hn) (ofReal_ne_zero.mpr hd.ne'),
      ofReal_sub, mul_comm, ← correction_diff z r hz a b hne hx.ne' hy'.ne', mul_comm]
  rw [he, div_ofReal_re, sub_re, correction_sum z r a b hr hy h] at hh
  have ht : ∑ i, W z a b i = 1 := weight_sum z hz a b hy h
  rw [← ht] at hh
  convert sub_pos.mpr hh using 1
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by
    have ht' : 0 < r^2 + lam z i^2 := by positivity
    field_simp
    ring

end Nikiforov.Balanced
