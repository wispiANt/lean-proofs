module
public import EvenHulls.CutsSmallPair
@[expose] public section
noncomputable section
namespace EvenHulls.Small
open Real

variable {m : ℕ}

def bval (m : ℕ) (T : ℕ → ℤ) := if m%2 = 1 then (20000:ℤ) else 2*(T (m/2-1)-2)

theorem base_lower {T : ℕ → ℤ} (hm : 4 ≤ m) (ht : Table m T) :
    (bval m T : ℝ) ≤ scale m * base m := by
  have hp := (alpha_trig hm).2
  unfold base bval
  split
  · norm_num [scale,radius]
    apply le_of_eq
    field_simp
    norm_num
  · have he : arg m (m/2-1) = π/2-alpha m := by
      have hu : 2*((m/2:ℕ):ℝ) = m := by exact_mod_cast (show 2*(m/2)=m by omega)
      have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      unfold arg alpha
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      field_simp
      linarith [congrArg (fun z => z * π) hu]
    have hh := ht (m/2-1) (by omega)
    rw [wave,he,sin_pi_div_two_sub,abs_le] at hh
    unfold scale
    push_cast
    linarith

def dist (i j : Fin m) := (i.val-j.val)+(j.val-i.val)

theorem p_lower {T : ℕ → ℤ} (hm : 4 ≤ m) (ht : Table m T) (i j : Fin m) :
    ((dval m T (dist i j) - 4:ℤ):ℝ) ≤
      scale m * |sin (((j.val:ℝ)-i.val)*(π/m))| / 2 := by
  have h := (abs_le.mp (ds_close ht (d := dist i j) (by unfold dist; omega))).1
  rw [ds_eq hm] at h
  push_cast
  have he : sin ((dist i j:ℝ)*(π/m)) ≤ |sin (((j.val:ℝ)-i.val)*(π/m))| := by
    unfold dist
    rcases le_total i.val j.val with hij|hji
    · rw [Nat.sub_eq_zero_of_le hij,zero_add,Nat.cast_sub hij]
      exact le_abs_self _
    · rw [Nat.sub_eq_zero_of_le hji,add_zero,Nat.cast_sub hji,← neg_sub (i.val:ℝ),neg_mul,sin_neg,abs_neg]
      exact le_abs_self _
  linarith [mul_le_mul_of_nonneg_left he (scale_pos hm).le]

def evalPath (m : ℕ) (T : ℕ → ℤ) (c : Fin m → ℕ) : ℤ :=
  (∑ i, ∑ j, (c i:ℤ)*c j*(dval m T (dist i j)-4)) +
  ∑ i, (c i:ℤ)*(4*(T i.val-2) + 2*bval m T)

theorem path_lower {T : ℕ → ℤ} (hm : 4 ≤ m) (ht : Table m T) (c : Fin m → ℕ) :
    (evalPath m T c:ℝ) ≤ 2 * scale m * (base m * (∑ i, c i:ℕ) + score m c) := by
  have hp := (alpha_trig hm).2
  have he : 2*scale m*radius m = 40000 := by unfold scale radius; field_simp
  have hq : ∀ i : Fin m, ((4*(T i.val-2)+2*bval m T:ℤ):ℝ) ≤
      2*scale m*(radius m*sin (arg m i.val) + base m) := by
    intro i
    have h := (abs_le.mp (ht i.val (by omega))).1
    unfold wave at h
    rw [mul_add,← mul_assoc,he]
    push_cast
    linarith [base_lower hm ht]
  unfold evalPath score
  push_cast
  rw [show ∀ x y z : ℝ, 2*scale m*(x+(y/4+z)) = scale m/2*y + 2*scale m*(z+x) by
    intros; ring]
  conv_rhs => rw [Finset.mul_sum,Finset.mul_sum (a := base m),← Finset.sum_add_distrib,Finset.mul_sum]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have h := mul_le_mul_of_nonneg_left (p_lower hm ht i j) (show 0 ≤ (c i:ℝ)*c j by positivity)
    push_cast at h
    exact h.trans_eq (by ring)
  · apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_left (hq i) (Nat.cast_nonneg (α := ℝ) (c i))
    push_cast at h
    exact h.trans_eq (by unfold arg; ring)

end EvenHulls.Small

