module

public import OrdinaryDiversity.Caps
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace FranklWang.Slice
noncomputable def ratio (m k j : ℕ) : ℝ :=
  ((m-k-j).choose (k-j) : ℝ) / (m-k).choose k

variable {m k j : ℕ}

theorem ratio_nonneg (m k j : ℕ) : 0 ≤ ratio m k j := by unfold ratio; positivity

theorem ratio_zero (hm : 2*k ≤ m) : ratio m k 0 = 1 := by
  have hp : 0 < ((m-k).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  simp [ratio,hp.ne']

theorem ratio_succ (hm : 2*k ≤ m) (hj : j < k) :
    ratio m k (j+1)*((m:ℝ)-k-j) = ratio m k j*((k:ℝ)-j) := by
  have e := Nat.add_one_mul_choose_eq (m-k-(j+1)) (k-(j+1))
  rw [show m-k-(j+1)+1 = m-k-j by omega,show k-(j+1)+1 = k-j by omega,mul_comm] at e
  have g : (((m-k-(j+1)).choose (k-(j+1))) : ℝ)*↑(m-k-j) =
      ((m-k-j).choose (k-j) : ℝ)*↑(k-j) := by exact_mod_cast e
  rw [Nat.cast_sub (by omega : j ≤ m-k),Nat.cast_sub (by omega : k ≤ m),
    Nat.cast_sub hj.le] at g
  unfold ratio
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,g]

theorem ratio_anti (hm : 2*k ≤ m) {i : ℕ} (hi : i ≤ j) (hj : j ≤ k) :
    ratio m k j ≤ ratio m k i := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have hp : 0 < (m:ℝ)-k-j := by
      have : (k:ℝ)+j < m := by exact_mod_cast (show k+j < m by omega)
      linarith
    apply le_trans _ (ih (by omega))
    apply le_of_mul_le_mul_right _ hp
    rw [ratio_succ hm hj]
    have : 2*(k:ℝ) ≤ m := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left (by linarith) (ratio_nonneg _ _ _)

theorem majorant (hk : 4 ≤ k) (hm : 2*k ≤ m) (hj : 1 ≤ j) (hjk : j ≤ k) :
    -((-1 : ℝ)^j * ratio m k j) * ((m:ℝ)-k)*((m:ℝ)-k-1)*((m:ℝ)-k-2) ≤
    (k:ℝ)*(k-1:ℝ)*((j:ℝ)*(m-j+1:ℝ)-(3*m-k-4:ℝ)) +
      (if j = 1 then (k:ℝ)*(m-2:ℝ)*(m-3:ℝ) else 0) := by
  have one := ratio_succ hm (show 0 < k by omega)
  rw [ratio_zero hm] at one
  norm_num at one
  have two := ratio_succ hm (show 1 < k by omega)
  have three := ratio_succ hm (show 2 < k by omega)
  norm_num at two three
  rcases (show j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl|rfl|h3
  · norm_num
    rw [one]
    exact le_of_eq (by ring)
  · norm_num
    linarith only [congrArg (fun x : ℝ => x*((m:ℝ)-k)*(m-k-2:ℝ)) two,
      congrArg (fun x : ℝ => x*(k-1:ℝ)*(m-k-2:ℝ)) one]
  have k4 : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hmk : 2*(k:ℝ) ≤ m := by exact_mod_cast hm
  have j3 : (3:ℝ) ≤ j := by exact_mod_cast h3
  have jk : (j:ℝ) ≤ k := by exact_mod_cast hjk
  have g : -((-1:ℝ)^j * ratio m k j) ≤ ratio m k 3 := by
    apply le_trans (neg_le_abs _)
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (ratio_nonneg _ _ _)]
    exact ratio_anti hm h3 hjk
  have gg := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right g (show (0:ℝ) ≤ m-k by linarith))
      (show (0:ℝ) ≤ m-k-1 by linarith)) (show (0:ℝ) ≤ m-k-2 by linarith)
  rw [ite_eq_right (by omega : j ≠ 1),add_zero]
  refine gg.trans (le_trans (b := (k:ℝ)*(k-1:ℝ)*(k-2:ℝ)) ?_ ?_)
  · linarith only [congrArg (fun x : ℝ => x*(m-k:ℝ)*(m-k-1:ℝ)) three,
      congrArg (fun x : ℝ => x*(m-k:ℝ)*(k-2:ℝ)) two,
      congrArg (fun x : ℝ => x*(k-1:ℝ)*(k-2:ℝ)) one]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (by linarith))
  nlinarith [mul_nonneg (sub_nonneg.mpr j3) (show 0 ≤ (m:ℝ)-j-2 by linarith)]

end FranklWang.Slice
