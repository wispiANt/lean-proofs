module

public import Myers.SparseSlope
public import Myers.SparseZ

@[expose] public section

namespace Myers.K7.Spr
open Rect
variable {s h m : ℕ} (c : Conditions s h m) (o : Bool)
include c

/-! Below the central step I_i / R_i² increases at least by a factor
of 17/2 per step to the left, enough for the linear cost of the odd case. -/
theorem steep {i : ℕ} (hi : 1 ≤ i) (him : i+1 ≤ m) :
    17/2 * I o s h (i+1) * (B s i)^2 ≤ (I o s h i : ℚ)*(B s (i+1))^2 := by
  have h1 := intercept_step o s h (show i ≤ h by have := c.sm; omega) c.s1
  have h2 : 16*((i:ℚ)+1) ≤ s := by exact_mod_cast (by have := c.big; omega : 16*(i+1) ≤ s)
  have h3 : 1 ≤ (i:ℚ) := by exact_mod_cast hi
  have h4 : 17/2*((i:ℚ)+1)^2 ≤ i*(i+s+1:ℚ) := by
    have h5 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℚ) i)
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ (i:ℚ)+1 by positivity)]
  rw [B_succ,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ = I o s h (i+1) * (B s i)^2 * (17/2*((i:ℚ)+1)^2) := by ring
    _ ≤ I o s h (i+1) * (B s i)^2 * (i*(i+s+1:ℚ)) := by gcongr
    _ = ((i:ℚ)*I o s h (i+1)) * (B s i)^2 * (i+s+1:ℚ) := by ring
    _ ≤ ((i+s+1:ℚ)*I o s h i) * (B s i)^2 * (i+s+1:ℚ) := by gcongr
    _ = _ := by ring

theorem I_center (hm : 2 ≤ m) :
    (if h=2*m then 3/4 else 2 : ℚ) * (B s m)^2 ≤ I o s h m := by
  have h1 := (central c o).1
  rw [center_I c o] at h1
  have h2 : (if h=2*m then 3/4 else 2 : ℚ) ≤ (I o s h m : ℚ)/(W s m*V o s m) := by
    split
    next he =>
      have h3 : 100/39 ≤ d o s h m := by rw [he]; exact even_size' c o hm
      linarith [even_l (s:=s) o he]
    next he =>
      have hh : h=2*m+1 := by have := c.lo; have := c.hi; omega
      linarith [odd_size c o hh,odd_l c o hh]
  rw [le_div_iff₀ (area_pos _ _ _)] at h2
  rw [pow_two]
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_V o s m) (Wpos s m).le) (by split <;> norm_num)) h2

def cost (h i : ℕ) : ℚ := 2*((h:ℚ)+1-2*i)+1/4

theorem I_small {i : ℕ} (hi : 1 ≤ i) (him : i < m) :
    cost h i * (B s i)^2 ≤ I o s h i := by
  suffices ∀ k i : ℕ, 1 ≤ i → i+1+k=m → cost h i * (B s i)^2 ≤ I o s h i by
    exact this (m-(i+1)) i hi (by omega)
  have hlo : 2*(m:ℚ) ≤ h := by exact_mod_cast c.lo
  have hhi : (h:ℚ) ≤ 2*m+1 := by exact_mod_cast c.hi
  intro k
  induction k with
  | zero =>
    intro i hi he
    have e := steep c o hi (by omega)
    rw [show i+1=m by omega] at e
    have hic : (i:ℚ)+1=m := by exact_mod_cast (by omega : i+1=m)
    have hc : cost h i ≤ 17/2*(if h=2*m then 3/4 else 2 : ℚ) := by
      unfold cost
      split
      next ht => have : (h:ℚ)=2*m := by exact_mod_cast ht
                 linarith
      next => linarith
    apply le_of_mul_le_mul_right _ (pow_pos (Bpos s m) 2)
    linarith only [e,mul_le_mul_of_nonneg_right hc
      (mul_nonneg (sq_nonneg (B s i)) (sq_nonneg (B s m))),
      mul_le_mul_of_nonneg_right (I_center c o (by omega)) (sq_nonneg (B s i))]
  | succ k ih =>
    intro i hi he
    have e := steep c o hi (by omega)
    have hic : (i:ℚ)+2 ≤ m := by exact_mod_cast (by omega : i+2 ≤ m)
    have hc : cost h i ≤ 17/2*cost h (i+1) := by unfold cost; push_cast; linarith
    apply le_of_mul_le_mul_right _ (pow_pos (Bpos s (i+1)) 2)
    linarith only [e,mul_le_mul_of_nonneg_right hc
      (mul_nonneg (sq_nonneg (B s i)) (sq_nonneg (B s (i+1)))),
      mul_le_mul_of_nonneg_right (ih (i+1) (by omega) (by omega)) (sq_nonneg (B s i))]

theorem small : Small o s h (m-1) := by
  have hh := c.lo
  refine ⟨by omega,fun i hi him => ?_⟩
  have hi' : i < m := by omega
  constructor
  · have h1 : B s i ≤ W s m := by unfold W B; exact_mod_cast R_mono s hi'.le
    have h2 : B s (h-m+1) ≤ B s (h-i+1) := by
      unfold B; exact_mod_cast R_mono s (show h-m+1 ≤ h-i+1 by omega)
    have h3 : 2*B s i ≤ B s (h-i+1) := by linarith [next_R c,Wpos s m]
    unfold B at h3
    exact_mod_cast h3
  have h1 := I_small c o hi hi'
  have h2 : (2:ℚ)*i ≤ h := by exact_mod_cast (by omega : 2*i ≤ h)
  unfold cost at h1
  have e := Nat.cast_nonneg (α := ℚ) (I o s h i)
  cases o
  · change 2*R s i*R s i ≤ I false s h i
    have h3 : 2*B s i*B s i ≤ I false s h i := by
      linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (B s i)),sq_nonneg (B s i)]
    unfold B at h3
    exact_mod_cast h3
  · change 2*R s i*((h+1-2*i)*R s i + 2*C s i) ≤ I true s h i
    have h3 : 2*B s i*(((h+1-2*i : ℕ):ℚ)*B s i + 2*C s i) ≤ I true s h i := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith [mul_le_mul_of_nonneg_right (C_small c hi'.le) (Bpos s i).le]
    unfold B at h3
    exact_mod_cast h3

end Myers.K7.Spr
