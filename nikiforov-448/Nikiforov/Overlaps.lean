module

public import Nikiforov.Perron

@[expose] public section
noncomputable section
open Finset Matrix
open Nikiforov.Balanced
namespace Nikiforov.Completion
variable {r : ℕ} (z : Fin r → ℝ)
def base (r : ℕ) : ℝ := (r:ℝ)/(r-1)
def total := ∑ i, z i

theorem overlaps (a : Fin r) :
    ∑ i, overlap z i * vec z i a = Real.sqrt (z a) := by
  have he (b : Fin r) : ∑ i, vec z i b * vec z i a = if b=a then 1 else 0 := by
    simpa only [pow_zero,mul_one,Matrix.one_apply] using (power_entry z 0 b a).symm
  simp only [overlap,dotProduct,Function.comp_apply,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,he]
  simp

variable (hz : ∀ i, 0 < z i)
include hz

theorem overlap_total : ∑ i, overlap z i^2 = total z := by
  simp_rw [sq]
  conv_lhs => enter [2,i,2]; unfold overlap dotProduct
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [Function.comp_apply, mul_left_comm (overlap z _) (Real.sqrt _), ← mul_sum,
    overlaps, ← pow_two, Real.sq_sqrt (hz i).le]

theorem coordinate_sum (i : Fin r) :
    lam z i * (∑ a, vec z i a / Real.sqrt (z a)) = ((r:ℝ)-1)*overlap z i := by
  have he (a : Fin r) : lam z i * (vec z i a/Real.sqrt (z a)) =
      overlap z i - Real.sqrt (z a)*vec z i a := by
    have ha := Real.sqrt_pos.mpr (hz a)
    rw [← mul_div_assoc,div_eq_iff ha.ne']
    have H := coordinate z i a
    linarith only [H,congrArg (fun t => vec z i a*t) (Real.sq_sqrt (hz a).le)]
  simp_rw [mul_sum,he,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [sub_mul,one_mul]
  rfl

theorem nonzero (hr : 2 ≤ r) (i : Fin r) : lam z i ≠ 0 := by
  intro h
  have H := coordinate_sum z hz i
  rw [h,zero_mul] at H
  have hr' : (1:ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have hc := (mul_eq_zero.mp H.symm).resolve_left (sub_pos.mpr hr').ne'
  have he (a : Fin r) : vec z i a = 0 := by
    have H := coordinate z i a
    rw [h,zero_add,hc,mul_zero] at H
    exact (mul_eq_zero.mp H).resolve_left (hz a).ne'
  have H := ortho z i i
  simp [he] at H

theorem overlap_inverse (hr : 2 ≤ r) :
    ∑ i, overlap z i^2 / lam z i = base r := by
  have hr' : (1:ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  rw [base,eq_div_iff (sub_pos.mpr hr').ne',sum_mul]
  have he (i : Fin r) : overlap z i^2 / lam z i * ((r:ℝ)-1) =
      ∑ a, (overlap z i*vec z i a)/Real.sqrt (z a) := by
    simp_rw [mul_div_assoc, ← mul_sum]
    have hn := nonzero z hz hr i
    field_simp
    linarith only [congrArg (fun t => overlap z i*t) (coordinate_sum z hz i)]
  simp_rw [he]
  rw [sum_comm]
  simp_rw [← sum_div,overlaps]
  have h₁ (a : Fin r) := div_self (Real.sqrt_pos.mpr (hz a)).ne'
  simp [h₁]

structure Normal (k : Fin r) : Prop where
  rank : 3 ≤ r
  pos : ∀ i, 0 < z i
  top : lam z k = 1

omit hz

variable {z} {k : Fin r}
theorem Normal.neg (h : Normal z k) {i : Fin r} (hi : i ≠ k) : lam z i < 0 := by
  have he := nonzero z h.pos (le_trans (by decide : 2 ≤ 3) h.rank) i
  exact lt_of_le_of_ne (le_of_not_gt fun hp => hi (unique_pos z (fun j => (h.pos j).le)
    hp (by rw [h.top]; norm_num))) he

theorem Normal.bound (h : Normal z k) (i : Fin r) : |lam z i| ≤ 1 := by
  simpa only [h.top] using abs_le z (fun j => (h.pos j).le) (i := k)
    (by rw [h.top]; norm_num) i

theorem Normal.mass (h : Normal z k) :
    total z - overlap z k^2 ≤ overlap z k^2 - base r ∧ overlap z k^2 ≤ total z := by
  have hn := overlap_total z h.pos
  have hb := overlap_inverse z h.pos (le_trans (by decide : 2 ≤ 3) h.rank)
  rw [← sum_erase_add _ _ (mem_univ k)] at hn hb
  rw [h.top,div_one] at hb
  constructor
  · have hle : ∑ i ∈ univ.erase k, overlap z i^2 ≤
        ∑ i ∈ univ.erase k, -(overlap z i^2/lam z i) := by
      refine sum_le_sum fun i hi => ?_
      have hl := h.neg (mem_erase.mp hi).1
      rw [← div_neg_eq_neg_div,le_div_iff₀ (neg_pos.mpr hl)]
      exact mul_le_of_le_one_right (sq_nonneg _) (by simpa [abs_of_neg hl] using h.bound i)
    rw [sum_neg_distrib] at hle
    linarith
  linarith [show 0 ≤ ∑ i ∈ univ.erase k, overlap z i^2 from sum_nonneg fun i _ => sq_nonneg _]

end Nikiforov.Completion
