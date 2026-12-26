module

public import CrossUniform.Ratio
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace CrossUniform.Numeric

noncomputable def x (p k : ℕ) : ℝ := (p:ℝ)/k
noncomputable def dn (p k j : ℕ) : ℝ := ((p-(j+1):ℕ):ℝ)/(p+x p k*(j+1:ℝ))
noncomputable def up (p k j : ℕ) : ℝ := ((k-(j+1):ℕ):ℝ)*x p k/(p+(j+1:ℝ))

variable {p k j i : ℕ}

theorem xpos (hp : 0 < p) (hk : p ≤ k) : 0 < x p k :=
  div_pos (by exact_mod_cast hp) (by exact_mod_cast hp.trans_le hk)

theorem xeq (hp : 0 < p) (hk : p ≤ k) : x p k*k = p :=
  div_mul_cancel₀ _ (by exact_mod_cast (hp.trans_le hk).ne')

theorem xle (hp : 0 < p) (hk : p ≤ k) : x p k ≤ 1 := by
  apply (div_le_iff₀ (by exact_mod_cast (hp.trans_le hk) : (0:ℝ) < k)).mpr
  rw [one_mul];exact_mod_cast hk

theorem dn_nonneg (p k j : ℕ) : 0 ≤ dn p k j := by unfold dn x; positivity
theorem up_nonneg (p k j : ℕ) : 0 ≤ up p k j := by unfold up x; positivity

theorem dn_lt (hp : 0 < p) (hk : p ≤ k) (j : ℕ) : dn p k j < 1 := by
  have := xpos hp hk
  unfold dn
  rw [div_lt_iff₀ (by positivity),one_mul]
  have h : ((p-(j+1):ℕ):ℝ) < p := by exact_mod_cast (by omega : p-(j+1)<p)
  nlinarith [show (0:ℝ) ≤ j by positivity]

theorem up_lt (hp : 0 < p) (hk : p ≤ k) (j : ℕ) : up p k j < 1 := by
  unfold up
  rw [div_lt_iff₀ (by positivity),one_mul]
  have h := mul_le_mul_of_nonneg_right
    (show ((k-(j+1):ℕ):ℝ) ≤ k by exact_mod_cast Nat.sub_le _ _) (xpos hp hk).le
  linarith [xeq hp hk,show (0:ℝ) ≤ j by positivity]

theorem dn_anti (hp : 0 < p) (hk : p ≤ k) {i j : ℕ} (hij : i ≤ j) :
    dn p k j ≤ dn p k i := by
  have hx := xpos hp hk
  unfold dn
  gcongr

theorem up_anti (hp : 0 < p) (hk : p ≤ k) {i j : ℕ} (hij : i ≤ j) :
    up p k j ≤ up p k i := by
  have hx := xpos hp hk
  unfold up
  gcongr

theorem factor (hp : 2 ≤ p) (hk : p < k) (hj : j < p) :
    Factor (x p k) (up p k j) (dn p k j) ((j+1:ℕ):ℝ) := by
  have hx := xpos (by omega : 0 < p) hk.le
  apply factor_nat hp hk hj
  · rw [up,div_mul_cancel₀ _ (by positivity),Nat.cast_sub (by omega : j+1 ≤ k)]
    push_cast
    change _ = (p:ℝ)-x p k*(j+1)
    linarith only [xeq (by omega : 0 < p) hk.le]
  · change dn p k j * ((p:ℝ)+x p k*(j+1)) = _
    rw [dn,div_mul_cancel₀ _ (by positivity),Nat.cast_sub hj]
    push_cast; rfl

/-- The binomial coefficient at rank s−j, set to zero for j > s
to account for truncated subtraction in ℕ. -/
def low (s k j : ℕ) : ℝ := if j ≤ s then (s+k).choose (s-j) else 0
def high (s k j : ℕ) : ℝ := (s+k).choose (s+j+1)

theorem low_step (s k j : ℕ) (hk : s+1 ≤ k) :
    low s k (j+1) = low s k j * x (s+1) k * dn (s+1) k j := by
  have hx := xpos (Nat.succ_pos s) hk
  have hx' := xeq (Nat.succ_pos s) hk
  by_cases hj : j < s
  · have eq := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq (s+k) (s-(j+1)))
    rw [show s-(j+1)+1 = s-j by omega,show s+k-(s-(j+1)) = k+(j+1) by omega] at eq
    push_cast at eq
    rw [low,ite_eq_left (show j+1 ≤ s from hj),low,ite_eq_left hj.le,dn,← mul_div_assoc,eq_div_iff (by positivity),
      show s+1-(j+1) = s-j by omega]
    linarith only [congrArg (fun z : ℝ => z*x (s+1) k) eq,
      congrArg (fun z : ℝ => z*((s+k).choose (s-(j+1)):ℝ)) hx']
  · rw [low,ite_eq_right (by omega : ¬j+1 ≤ s),dn,show s+1-(j+1) = 0 by omega]
    simp

theorem high_step (s k j : ℕ) (_hk : s+1 ≤ k) :
    x (s+1) k * high s k (j+1) = high s k j * up (s+1) k j := by
  have eq := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq (s+k) (s+j+1))
  rw [show s+k-(s+j+1) = k-(j+1) by omega] at eq
  push_cast at eq
  rw [high,high,up,← mul_div_assoc,eq_div_iff (by positivity),
    show s+(j+1)+1 = s+j+1+1 by omega]
  push_cast
  linarith only [congrArg (fun z : ℝ => z*x (s+1) k) eq]

theorem high_zero (s k : ℕ) (hk : s+1 ≤ k) :
    x (s+1) k * high s k 0 = low s k 0 := by
  have eq := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq (s+k) s)
  rw [show s+k-s = k by omega] at eq
  rw [high,low,ite_eq_left (Nat.zero_le _),Nat.sub_zero,Nat.add_zero,x,div_mul_eq_mul_div,
    div_eq_iff (by exact_mod_cast (by omega : k ≠ 0) : (k:ℝ) ≠ 0),mul_comm]
  push_cast at eq ⊢
  exact eq

end CrossUniform.Numeric
