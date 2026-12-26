module

public import Chet.LargeDefs
public import Mathlib.Basic.Real.Basic

@[expose] public section
noncomputable section
namespace Chet.Large

def widths (m : ℕ) (h : ℝ) (i : ℕ) : ℝ :=
  if _ : i < m then
    (h/i + (1-i*h-h)*widths m h (i+1))/(1-i*h+2*h)
  else 0
termination_by m-i

theorem box_exists (m : ℕ) (hm : 128 ≤ m) : ∃ (h : ℝ) (L : ℕ → ℝ), Box m h L := by
  have p : (128:ℝ) ≤ m := by exact_mod_cast hm
  have mp : (0:ℝ) < m := by linarith
  let h : ℝ := 1/m
  have hp : 0 < h := by unfold h; positivity
  have hb : h ≤ 1/128 := one_div_le_one_div_of_le (by norm_num) p
  have e : (m:ℝ)*h = 1 := by rw [mul_comm]; exact div_mul_cancel₀ _ mp.ne'
  refine ⟨h,widths m h,hp,hb,e,?_,?_⟩
  · rw [widths,dite_eq_right (lt_irrefl _)]
  intro i hi him
  have ip : (0:ℝ) < i := by exact_mod_cast hi
  have u := mul_lt_mul_of_pos_right (show (i:ℝ) < m by exact_mod_cast him) hp
  have v : 0 < 1-i*h+2*h := by linarith
  rw [widths,dite_eq_left him,mul_comm (1-i*h+2*h),div_mul_cancel₀ _ v.ne',add_sub_cancel_right,
    mul_comm,div_mul_cancel₀ _ ip.ne']
