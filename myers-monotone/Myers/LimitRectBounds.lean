module

public import Myers.LimitRectNum
public import Myers.ContinuumBase

@[expose] public section

/-! Relate the rational computations to the real comparison kernel. -/
namespace Myers.K7.Limit.Rect
open Finset

private theorem homogeneous {k i : ℕ} {a d r c b : ℝ} (hi : i ≤ k) (hd : 0 < d)
    (hc : 0 < c) (hr : r = a/d) :
    b*a^i*(2*d-a)^(k-i)/(c*d^k) =
      (2^k/c)*(b*(r/2)^i*(1-r/2)^(k-i)) := by
  have h1 : r/2 = a/(2*d) := by rw [hr]; field_simp
  have h2 : 1-r/2 = (2*d-a)/(2*d) := by rw [hr]; field_simp
  rw [h2, h1, div_pow, div_pow, ← mul_div_assoc b (a^i) ((2*d)^i), div_mul_div_comm,
    ← pow_add, Nat.add_sub_of_le hi, mul_pow]
  field_simp

theorem qArea_eq (s t : ℕ) (r : ℚ) : (qArea s t r : ℝ) = betaArea s t r := by
  have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hc : 0 < ((s+t).choose s : ℝ) := by
    exact_mod_cast Nat.choose_pos (show s ≤ s+t by omega)
  have hr : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
    exact_mod_cast (Rat.num_div_den r).symm
  unfold qArea betaArea total raw
  dsimp only
  push_cast
  rw [Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => homogeneous (Finset.mem_Icc.mp hi).2 hd hc hr

variable {o : Bool} {s : ℕ} {x : ℝ} {n r : ℚ}

theorem lowerU_ok (hs : 2 ≤ s) (hu : ∀ x y, 0 ≤ x → x ≤ y → U0 o s x ≤ U0 o s y)
    (hr : 0 ≤ r) (h2 : r ≤ 2) (hx : (r:ℝ)^s ≤ x) :
    (lowerU o s r : ℝ) ≤ U0 o s x := by
  have hr' : 0 ≤ (r : ℝ) := by exact_mod_cast hr
  apply le_trans _ (hu _ x (pow_nonneg hr' _) hx)
  rw [lowerU, qArea_eq, U0, area, rt, Real.pow_rpow_inv_natCast hr' (by omega),
    min_eq_right (by exact_mod_cast h2)]

theorem upperU_ok (hs : 2 ≤ s) (hu : ∀ x y, 0 ≤ x → x ≤ y → U0 o s x ≤ U0 o s y)
    (hr : 0 ≤ r) (hx : 0 ≤ x) (hx' : x ≤ (r:ℝ)^s) :
    U0 o s x ≤ (upperU o s (min 2 r) : ℝ) := by
  have hr' : 0 ≤ (r : ℝ) := by exact_mod_cast hr
  apply le_trans (hu _ _ hx hx')
  rw [upperU, qArea_eq, U0, area, rt, Real.pow_rpow_inv_natCast hr' (by omega)]
  push_cast
  exact le_rfl

theorem plus_ok (hr : (r:ℝ) ≤ rt s x) : ellPlus o s n x ≤ (plus o s n r : ℝ) := by
  unfold ellPlus plus
  push_cast
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by linarith)) _

theorem mass_eq (o : Bool) (s : ℕ) : D0 o s = (mass o s : ℝ) := by
  unfold D0 total mass
  push_cast
  rfl

theorem error_ok (o : Bool) (s : ℕ) (n : ℚ) : delta o s n = (error o s n : ℝ) := by
  cases o <;> simp [delta,delta1,error,mass_eq]

end Myers.K7.Limit.Rect
