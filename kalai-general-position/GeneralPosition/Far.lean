module

public import GeneralPosition.Tail

@[expose] public section

namespace Cascade.Far
noncomputable section

def root (c : ℕ) : ℝ := (c:ℝ) ^ ((400:ℝ)⁻¹)
def phi (c : ℕ) : ℝ := root c / ((c:ℝ)-7)
def tau (c : ℕ) : ℝ := 1.03*root c / ((c:ℝ)-7)^2
def reserve (c : ℕ) : ℝ := 1.03*(400/399)*phi c

theorem root_pow (c : ℕ) : root c ^ 400 = c := by
  simpa [root] using Real.rpow_inv_natCast_pow (x := (c:ℝ)) (by positivity) (by decide : (400:ℕ) ≠ 0)

theorem root_nn (c : ℕ) : 0 ≤ root c := by unfold root; positivity

theorem root_one {c : ℕ} (h : 1 ≤ c) : 1 ≤ root c := by
  exact Real.one_le_rpow (by exact_mod_cast h) (by norm_num)

theorem root_bound {c : ℕ} (h : 1 ≤ c) :
    root (c+1) ≤ root c*(1+1/(400*c)) := by
  have hc : (1:ℝ) ≤ c := by exact_mod_cast h
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(400*c) by
    exact le_trans (by norm_num : (-2:ℝ) ≤ 0) (by positivity)) 400
  apply le_of_pow_le_pow_left₀ (by decide : (400:ℕ) ≠ 0) (by have := root_nn c; positivity)
  rw [root_pow,mul_pow,root_pow,Nat.cast_add,Nat.cast_one]
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg c))
  push_cast
  field_simp
  linarith

theorem reserve_step {c : ℕ} (h : 23 ≤ c) :
    reserve (c+1)+tau (c+1) ≤ reserve c := by
  have hc : (23:ℝ) ≤ c := by exact_mod_cast h
  have hx : 0 < (c:ℝ)-7 := by linarith
  have hy : 0 < (c:ℝ)+1-7 := by linarith
  have hr := root_one (show 1 ≤ c by omega)
  have hr' := root_one (show 1 ≤ c+1 by omega)
  have hb := root_bound (show 1 ≤ c by omega)
  have ha : root (c+1)*((c:ℝ)+1-7) ≤ root c*((c:ℝ)+1-7)+root c/400 := by
    apply (mul_le_mul_of_nonneg_right hb hy.le).trans
    field_simp
    linarith
  have hl : root c*((c:ℝ)+1-7)-root (c+1)*((c:ℝ)-7) ≥ 399/400*root (c+1) := by
    by_cases hu : root c ≤ root (c+1)
    · linarith
    have := mul_le_mul_of_nonneg_right (le_of_not_ge hu) hx.le
    linarith
  unfold reserve phi tau
  push_cast
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hl hy.le,hr']

theorem reserve_nn {c : ℕ} (h : 23 ≤ c) : 0 ≤ reserve c := by
  have hc : (23:ℝ) ≤ c := by exact_mod_cast h
  have hx : 0 < (c:ℝ)-7 := by linarith
  have := root_nn c
  unfold reserve phi
  positivity

theorem root_24 : root 24 ≤ 1.01 := by
  apply le_of_pow_le_pow_left₀ (by decide : (400:ℕ) ≠ 0) (by norm_num)
  rw [root_pow]
  rw [show (400:ℕ) = 100*4 by decide,pow_mul]
  norm_num

theorem reserve_23 : reserve 23 + 12*0.00122 ≤ 0.08 := by
  have h : root 23 ≤ root 24 :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  unfold reserve phi
  push_cast
  linarith only [h,root_24]

theorem rate_mono {c : ℕ} (h : 24 ≤ c) :
    ((c:ℝ)+1)*tau c ≤ 25*(1.03*1.01/17^2) := by
  have hphi : phi c ≤ phi 24 := by
    induction c, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have h := reserve_step (show 23 ≤ j by omega)
      have ht : 0 ≤ tau (j+1) := by unfold tau; have := root_nn (j+1); positivity
      unfold reserve at h
      linarith
  have hc : (24:ℝ) ≤ c := by exact_mod_cast h
  have hx : 0 < (c:ℝ)-7 := by linarith
  have hm : phi c ≤ 1.01/17 := hphi.trans (by
    unfold phi
    push_cast
    linarith only [root_24])
  have hb : ((c:ℝ)+1)/((c:ℝ)-7) ≤ 25/17 := by
    rw [div_le_iff₀ hx]
    linarith
  have hp : 0 ≤ phi c := div_nonneg (root_nn c) hx.le
  have ht := mul_le_mul hb hm hp (by norm_num)
  unfold phi at ht
  unfold tau
  field_simp at ht ⊢
  linarith

end
end Cascade.Far
