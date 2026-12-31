module

public import AlonThree.Tower

@[expose] public section

/-!
# Dyadic erasure rates for the ascending tower

The rates are positive reals. Their comparison reduces to inequalities
between natural exponents. In particular the threshold for `RateBounds` depends
only on b and C and applies to every level at once.
-/

namespace AlonThree.Stage
open Filter
noncomputable section

abbrev growth (b : ℕ) := 20*(b+1)
def slotRate (b v : ℕ) : ℝ := 1 / 2^(4*growth b*v)
def siteCeiling (b v : ℕ) : ℝ := 1 / 2^(5*growth b*v)
def exteriorRate (b v i : ℕ) : ℝ := siteCeiling b v * (1 - 1 / 2^(i+1))

theorem slotRate_pos (b v : ℕ) : 0 < slotRate b v := by unfold slotRate; positivity

theorem slotRate_le_one (b v : ℕ) : slotRate b v ≤ 1 := by
  unfold slotRate
  exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

theorem siteCeiling_pos (b v : ℕ) : 0 < siteCeiling b v := by unfold siteCeiling; positivity

theorem exteriorRate_bounds (b v i : ℕ) :
    0 < exteriorRate b v i ∧ exteriorRate b v i ≤ siteCeiling b v := by
  have h : 1 < (2:ℝ)^(i+1) := one_lt_pow₀ (by norm_num) (by omega)
  unfold exteriorRate
  exact ⟨mul_pos (siteCeiling_pos b v) (sub_pos.mpr ((div_lt_one (by positivity)).mpr h)),
    mul_le_of_le_one_right (siteCeiling_pos b v).le (sub_le_self _ (by positivity))⟩

theorem base_rate {v : ℕ} {c : ℝ} (a : Stage c v) (b : ℕ) :
    Fintype.card a.V * siteCeiling b v ≤ slotRate b v := by
  unfold siteCeiling slotRate
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h : (Fintype.card a.V : ℝ) ≤ 2^v := by exact_mod_cast a.size
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have := Nat.le_mul_of_pos_left v (by unfold growth; omega : 0 < growth b)
  nlinarith

theorem unit_rate (b v : ℕ) :
    ((units v : ℝ) * ((units v)^b : ℕ)) * slotRate b v ≤ 1 / 2^v := by
  unfold units slotRate
  push_cast
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← pow_mul, ← pow_add, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  unfold growth
  nlinarith

theorem rise_rate (b v M : ℕ) :
    (((units v : ℝ) * ((units v)^b : ℕ)) * slotRate b v)^(M+1) ≤ 1 / 2^(v*M) := by
  have h := pow_le_pow_left₀
    (by have := slotRate_pos b v; positivity) (unit_rate b v) (M+1)
  rw [div_pow, one_pow, ← pow_mul (2:ℝ)] at h
  exact h.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.le_succ _))))

/-- The fault bound for one rise and its margin at the next slot rate. -/
def RateBounds (b C v : ℕ) : Prop :=
  let M := omitCount v / 4
  (((units v : ℝ) * ((units v)^b : ℕ)) * slotRate b v)^(M+1) ≤ 1 / 2^(v*M) ∧
    1 / (2:ℝ)^(v*M) ≤ slotRate b (C*v) / 4

theorem eventual_rates (b C : ℕ) : ∀ᶠ v : ℕ in atTop, RateBounds b C v := by
  filter_upwards [eventually_ge_atTop ((4*growth b*C + 2)*4)] with v hv
  let M := omitCount v / 4
  have hm : 4*growth b*C + 2 ≤ M := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    exact hv.trans ((Nat.lt_two_pow_self (n := v)).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ⟨rise_rate b v M, ?_⟩
  change 1 / (2:ℝ)^(v*M) ≤ slotRate b (C*v) / 4
  rw [slotRate, div_div]
  apply one_div_le_one_div_of_le (by positivity)
  rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith [Nat.mul_le_mul_right v hm]

end

theorem tower_rates (b C : ℕ) (hc : 20*(b+1) ≤ C) :
    ∀ᶠ v : ℕ in atTop, ∀ i : ℕ, RateBounds b C (scale C v i) := by
  obtain ⟨N, large⟩ := eventually_atTop.mp (eventual_rates b C)
  filter_upwards [eventually_ge_atTop N] with v hv i
  rw [scale_eq]
  exact large _ (hv.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))))

theorem exteriorRate_gap (b C v i : ℕ) (hc : 20*(b+1) ≤ C) (hv : 1 ≤ v) :
    1 / (2:ℝ)^(6*growth b*scale C v i) ≤ exteriorRate b v (i+1) - exteriorRate b v i := by
  have hi : v+i ≤ scale C v i := by
    induction i with
    | zero => simp [scale]
    | succ i ih =>
      rw [scale]
      have := Nat.mul_le_mul_right (scale C v i) (by omega : 2 ≤ C)
      omega
  have eq : exteriorRate b v (i+1) - exteriorRate b v i =
      1 / 2^(5*growth b*v + (i+1+1)) := by
    unfold exteriorRate siteCeiling
    rw [pow_add (2:ℝ) (5*growth b*v), pow_succ _ (i+1)]
    ring
  rw [eq]
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  have hm := Nat.mul_le_mul_left (6*growth b) hi
  have hg : 20 ≤ growth b := by unfold growth; omega
  nlinarith

/-- List sizes for a descent, with all fractions cleared. Here u = f v,
and the placement parameters have r = 1000u and w = 100r. -/
theorem list_sizes {n D x a u r w b τ : ℕ} (count : n = D*a+x)
    (block : a ≤ 2^u) (small : x * 2^(50*r) ≤ n)
    (large : n ≤ x * 2^(2*w)) (size : 2^(10*b*τ) ≤ n)
    (pos : 0 < u) (hr : u ≤ r) (hw : 100*r ≤ w) (hb : 1 ≤ b) (ht : u ≤ τ) :
    2^(3*r) * x ≤ D ∧ n ≤ D * 2^(4*w) ∧ 3*n ≤ x * 2^(4*w) ∧ (2^τ)^b ≤ D := by
  have half : x * 2 ≤ n :=
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : 50*r ≠ 0) 2)).trans small
  have core : n ≤ D * 2^(u+1) := by
    rw [pow_succ, ← mul_assoc]
    have := Nat.mul_le_mul_left D block
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^(u+1))
    rw [mul_comm _ x, mul_assoc, ← pow_add]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))).trans
      (small.trans core)
  · exact core.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  · refine (Nat.mul_le_mul_left _ large).trans ?_
    rw [mul_left_comm]
    apply Nat.mul_le_mul_left
    refine (Nat.mul_le_mul_right _ (by decide : 3 ≤ 2^2)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^(u+1))
    rw [← pow_mul, ← pow_add]
    refine (Nat.pow_le_pow_right (by decide) ?_).trans (size.trans core)
    rw [mul_assoc 10, mul_comm τ b]
    have := Nat.le_mul_of_pos_left τ hb
    omega

end AlonThree.Stage
