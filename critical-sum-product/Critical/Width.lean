module
public import Critical.Star
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset CrossMany Real
namespace Critical.One

theorem log72 : log 72 < 9/2 := by
  rw [show (72:ℝ) = 2^3*3^2 by norm_num,log_mul (by norm_num) (by norm_num),log_pow,log_pow]
  norm_num
  linarith [log_two_lt_d9,log_three_lt_d9]

theorem width {s w : ℝ} (a : 0 < s) (b : s < 1/2) (u : 0 < w) (v : w < 1/8) :
    ∃ k : ℕ, 1 ≤ k ∧ ((1-s)^k)^2 ≤ w/9 ∧ k*s*w < 3/8 := by
  let L := log (9/w)
  have z : 0 < L := log_pos ((lt_div_iff₀ u).mpr (by linarith))
  let k := ⌈L/(2*s)⌉₊
  have l : L ≤ k*(2*s) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have h : (k:ℝ) < L/(2*s)+1 := Nat.ceil_lt_add_one (by positivity)
  have le : 1 ≤ k := Nat.ceil_pos.mpr (by positivity)
  refine ⟨k,le,?_,?_⟩
  · have q : 0 < 1-s := by linarith
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_pow,show w/9=(9/w)⁻¹ by rw [inv_div],log_inv]
    push_cast
    linarith only [l,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos q) (Nat.cast_nonneg (α := ℝ) k)]
  have d : L*w < 9/2*w + 1/8-w := by
    have e : L = log 72 + log (1/(8*w)) := by
      rw [← log_mul (by norm_num) (by positivity)]
      unfold L
      congr 1; field_simp; ring
    rw [e]
    have g := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by positivity : 0 < 1/(8*w))) u.le
    rw [sub_mul,show 1/(8*w)*w=1/8 by field_simp] at g
    linarith [mul_lt_mul_of_pos_right log72 u]
  have m := (lt_div_iff₀ (by positivity : 0 < 2*s)).mp
    (show (k:ℝ)-1 < L/(2*s) by linarith)
  linarith only [mul_lt_mul_of_pos_right m u,d,mul_lt_mul_of_pos_right b u,v]

variable {r : ℕ} {p : Fin r → ℝ}

theorem sigma_max (hp : Parameters p) {a : Fin r} (h : 1/2 < 1-p a) (j : Fin r) :
    σ (p j) ≤ σ (p a) := by
  by_cases e : a = j
  · rw [e]
  have l := pair hp e
  apply le_of_sq_le_sq _ (sigma_pos (hp.valid a)).le
  rw [sigma_sq (hp.valid j),sigma_sq (hp.valid a)]
  nlinarith [mul_nonneg (sub_nonneg.mpr l) (by linarith : 0 ≤ p j-p a)]

theorem extra_bound (hp : Parameters p) (hr : 3 ≤ r) (h : 15/64 < G p)
    {a : Fin r} (f : 1/2 < 1-p a) :
    ∃ b, a ≠ b ∧ (∑ j ∈ rest a b, (1-p j)) ≤ p a * (8*(1/4-G p))^2 := by
  let w := 8*(1/4-G p)
  have l : 0 < w := by unfold w; linarith [(two_small hp hr).1]
  have u : w < 1 := by unfold w; linarith
  obtain ⟨i,j,e,g⟩ := (two_small hp hr).2 h
  have z := g.trans_le (mul_le_mul_of_nonneg_left (sigma_max hp f j) l.le)
  have m : a = i ∨ a = j := by
    by_contra! d
    have t : a ∈ rest i j := mem_erase.mpr ⟨d.2,mem_erase.mpr ⟨d.1,mem_univ _⟩⟩
    exact (single_le_sum (f := fun x => σ (p x)) (fun x _ =>
      (sigma_pos (hp.valid x)).le) t).not_gt (z.trans
        (mul_lt_of_lt_one_left (sigma_pos (hp.valid a)) u))
  obtain ⟨b,ab,d⟩ : ∃ b, a ≠ b ∧ rest a b = rest i j := by
    rcases m with rfl|rfl
    · exact ⟨j,e,rfl⟩
    exact ⟨i,e.symm,erase_right_comm⟩
  refine ⟨b,ab,?_⟩
  rw [← d] at z
  apply le_of_mul_le_mul_left _ (hp.omit a).1
  rw [mul_sum]
  calc
    _ ≤ ∑ j ∈ rest a b, σ (p j)^2 := by
      apply sum_le_sum
      intro j hj
      rw [sigma_sq (hp.valid j)]
      exact mul_le_mul_of_nonneg_right (pair hp (mem_erase.mp (mem_erase.mp hj).2).1.symm)
        (hp.omit j).1.le
    _ ≤ (∑ j ∈ rest a b, σ (p j))^2 :=
      sum_sq_le_sq_sum_of_nonneg fun j _ => (sigma_pos (hp.valid j)).le
    _ ≤ (w*σ (p a))^2 :=
      pow_le_pow_left₀ (sum_nonneg fun j _ => (sigma_pos (hp.valid j)).le) z.le _
    _ = _ := by rw [mul_pow,sigma_sq (hp.valid a)]; unfold w; ring
end Critical.One
