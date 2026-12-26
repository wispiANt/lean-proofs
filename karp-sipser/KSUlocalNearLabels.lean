module
public import KSUlocalNearMass
public import KSApprox
@[expose] public section
namespace ULocal
open Finset KSRandom KSAttachment
noncomputable section
variable {n k a : ℕ} {c d z D τ ρ κ ξ : ℝ}

def levy (c z : ℝ) := Real.exp z * c / z^2

theorem choose_extra (hn : 0 < (n:ℝ)) (hk : 0 < k) (hκ : 0 < κ) (low : κ*n ≤ k)
    (ha : k ≤ a) (high : (a:ℝ) ≤ (1+τ)*k) (hρ : 0 ≤ ρ) (hc : 0 < c) (hz : 0 < z) :
    (n.choose a : ℝ) * phi z (c/n) k ^ excess k a ρ ≤
      (n:ℝ)^k / k.factorial * Real.exp (k*(levy c z*τ + ρ/κ)) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ha
  have f : (k.factorial:ℝ)*(k:ℝ)^t ≤ (k+t).factorial := by
    clear high ha
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ,← mul_assoc,Nat.add_succ,Nat.factorial_succ,Nat.cast_mul]
      conv_rhs => rw [mul_comm]
      exact mul_le_mul ih (Nat.cast_le.mpr (by omega)) (by positivity) (by positivity)
  have fp : (0:ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have b : (n:ℝ)/k ≤ Real.exp (1/κ) := by
    refine le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    rw [div_le_div_iff₀ kp hκ]
    linarith
  let r := excess k (k+t) ρ
  have rt : r ≤ t := by
    apply Nat.ceil_le.mpr
    push_cast
    linarith [mul_nonneg hρ kp.le]
  have rt' : (r:ℝ) ≤ τ*k := by
    push_cast at high
    linarith [show (r:ℝ) ≤ t from Nat.cast_le.mpr rt]
  have rem : ((t-r:ℕ):ℝ) ≤ ρ*k := by
    have g : (((k+t:ℕ):ℝ)-k-ρ*k) ≤ r := Nat.le_ceil _
    rw [Nat.cast_sub rt]
    push_cast at g
    linarith
  have phi_nn : 0 ≤ phi z (c/n) k := by unfold phi; positivity
  refine (mul_le_mul_of_nonneg_right ((Nat.choose_le_pow_div (k+t) n).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity : (0:ℝ) < k.factorial*(k:ℝ)^t) f)) (pow_nonneg phi_nn r)).trans ?_
  rw [pow_add,mul_div_mul_comm,← div_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have L : 0 ≤ levy c z := by unfold levy; positivity
  have eq : ((n:ℝ)/k)*phi z (c/n) k = levy c z := by unfold phi levy; field_simp
  have exp : levy c z ≤ Real.exp (levy c z) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  calc
    _ = (levy c z)^r * ((n:ℝ)/k)^(t-r) := by
        rw [← eq,mul_pow,mul_right_comm,← pow_add,Nat.add_sub_of_le rt]
    _ ≤ Real.exp (levy c z)^r * Real.exp (1/κ)^(t-r) :=
      mul_le_mul (pow_le_pow_left₀ L exp _) (pow_le_pow_left₀ (by positivity) b _)
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
      have j := mul_le_mul_of_nonneg_right rem (show (0:ℝ) ≤ 1/κ by positivity)
      rw [mul_add,div_eq_mul_one_div ρ]
      linarith only [j,mul_le_mul_of_nonneg_right rt' L]

theorem near_label (hn : 0 < (n:ℝ)) (hk : 0 < k) (hκ : 0 < κ) (low : κ*n ≤ k)
    (ha : k ≤ a) (high : (a:ℝ) ≤ (1+τ)*k) (hρ : 0 ≤ ρ) (hc : 0 < c) (hz : 0 < z) :
    (n.choose k : ℝ) * (n.choose a * phi z (c/n) k ^ excess k a ρ) *
      nearFront (c/n) k ≤ (c^2)^k * Real.exp (k*(levy c z*τ+ρ/κ)) := by
  have cen : ((2*k).factorial : ℝ) ≤ 2^(2*k)*k.factorial*k.factorial := by
    have h := Nat.mul_le_mul_right k.factorial
      (Nat.mul_le_mul_right k.factorial (Nat.choose_le_two_pow (k+k) k))
    rw [Nat.add_choose_mul_factorial_mul_factorial,← two_mul] at h
    exact_mod_cast h
  have p : 0 ≤ (c/n)^(2*k) := by rw [pow_mul]; positivity
  have fp : (0:ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  unfold nearFront
  refine (mul_le_mul (mul_le_mul (Nat.choose_le_pow_div _ _)
    (choose_extra hn hk hκ low ha high hρ hc hz) (by unfold phi; positivity) (by positivity))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right cen p) (by positivity))
      (by positivity) (by positivity)).trans ?_
  apply le_of_eq
  rw [div_pow,← pow_mul,show 2*k=k+k by omega,pow_add,pow_add,pow_add]
  field_simp

def fifth (ξ : ℝ) := ∑' i : ℕ, (i:ℝ)^5 * ξ^i

theorem fifth_lower (hx : 0 ≤ ξ) (hx' : ξ < 1) (k : ℕ) :
    (k:ℝ)^5 * ξ^k ≤ fifth ξ := by
  simpa [fifth] using (summable_pow_mul_geometric_of_norm_lt_one 5
    (show ‖ξ‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg hx])).sum_le_tsum
      ({k} : Finset ℕ) (fun _ _ => by positivity)

theorem poly_bound (hn : 0 < (n:ℝ)) (hκ : 0 < κ) (low : κ*n ≤ k)
    (hk : k ≤ n) (ha : a ≤ n) (hx : 0 ≤ ξ) (hx' : ξ < 1) :
    ↑(k*a+1)*(ξ:ℝ)^k ≤ (2 * fifth ξ / κ^5) / (n:ℝ)^3 := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from Nat.cast_pos.mp hn)
  have b : ((k*a+1 : ℕ) : ℝ) ≤ 2*(n:ℝ)^2 := by
    have l : (k:ℝ)*a ≤ (n:ℝ)*n := by exact_mod_cast Nat.mul_le_mul hk ha
    push_cast
    nlinarith
  have lim := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) low 5)
    (pow_nonneg hx k)).trans (fifth_lower hx hx' k)
  refine (mul_le_mul_of_nonneg_right b (pow_nonneg hx k)).trans ?_
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  linarith only [lim]

def nearRate (c d z D τ ρ κ : ℝ) := c^2 * Real.exp (d+8*z+D*τ+(levy c z*τ+ρ/κ))

theorem label_est (hn : 0 < (n:ℝ)) (hκ : 0 < κ) (low : κ*n ≤ k) (hk : k ≤ n) (ha : a ≤ n)
    (le : k ≤ a) (high : (a:ℝ) ≤ (1+τ)*k) (hρ : 0 ≤ ρ) (hc : 0 < c) (hz : 0 < z)
    (hr : nearRate c d z D τ ρ κ < 1) :
    (n.choose k : ℝ)*n.choose a *
      (↑(k*a+1) * (nearFront (c/n) k * Real.exp (k*(8*z+D*τ)) *
        phi z (c/n) k ^ excess k a ρ) * Real.exp (k*d)) ≤
        (2 * fifth (nearRate c d z D τ ρ κ) / κ^5) / (n:ℝ)^3 := by
  have kp : 0 < k := Nat.cast_pos.mp ((mul_pos hκ hn).trans_le low)
  refine le_trans ?_ (poly_bound hn hκ low hk ha (by unfold nearRate; positivity) hr)
  have g := mul_le_mul_of_nonneg_right (near_label hn kp hκ low le high hρ hc hz)
    (show (0:ℝ) ≤ ↑(k*a+1) * Real.exp (k*(8*z+D*τ)) * Real.exp (k*d) by positivity)
  unfold nearRate
  rw [mul_pow,← Real.exp_natCast_mul,
    show (k:ℝ)*(d+8*z+D*τ+(levy c z*τ+ρ/κ)) =
      k*(levy c z*τ+ρ/κ)+(k*(8*z+D*τ)+k*d) by ring,
    Real.exp_add,Real.exp_add _ (k*d)]
  linarith only [g]

end
end ULocal
