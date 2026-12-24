module

public import OddHulls.B.Rounded

/-! Target `uniform`: `lowerUniform ≤ lowerRounded` for `k ≥ 31`, term by term.
The leading terms in `t` are kept exactly, so the comparison holds for every `k`, however small the difference is. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.B
open Real Finset
open Chains (ang rad)

variable {k m : ℕ}

/-- The bracket with the cosine of the middle. `a = |z|`. -/
theorem mid_cos {t : ℝ} (ht : 0 < t) (h1 : t ≤ 0.102) (z : ℝ) :
    |z * sin t - (1 - t ^ 2 / 2) * sin (z * t)| ≤ t ^ 3 * (|z| * 0.334 + |z| ^ 3 / 6) := by
  have b := abs_le.mp (sin_bound (x := t) (by rw [abs_of_pos ht]; linarith))
  rw [abs_of_pos ht] at b
  have e := sin_scaled ht z
  have t2 : t ^ 2 ≤ 0.0105 := by nlinarith
  have q0 : 0 ≤ 1 - t ^ 2 / 2 := by linarith
  have a1 : |sin t - t + t ^ 3 / 2| ≤ t ^ 3 * 0.334 := by
    have : t ^ 5 / 100 ≤ t ^ 3 * 0.0006 := by have := mul_le_mul_of_nonneg_left t2 (pow_pos ht 3).le; nlinarith
    have := pow_pos ht 3
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have a2 : |(1 - t ^ 2 / 2) * (t * (z - sin (z * t) / t))| ≤ t ^ 3 * (|z| ^ 3 / 6) := by
    rw [abs_mul, abs_mul, abs_of_nonneg q0, abs_of_pos ht]
    have h3 := mul_le_mul_of_nonneg_left e ht.le
    have h4 : 0 ≤ t * |z - sin (z * t) / t| := by positivity
    have : (1 - t ^ 2 / 2) * (t * |z - sin (z * t) / t|) ≤ t * |z - sin (z * t) / t| := by nlinarith [sq_nonneg t]
    refine this.trans (h3.trans (le_of_eq (by ring)))
  rw [show z * sin t - (1 - t ^ 2 / 2) * sin (z * t) = z * (sin t - t + t ^ 3 / 2) + (1 - t ^ 2 / 2) * (t * (z - sin (z * t) / t)) by
    field_simp; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul z, mul_add]
  have := mul_le_mul_of_nonneg_left a1 (abs_nonneg z)
  linarith

/-- The bracket with the sine of the middle. -/
theorem mid_sin {t z : ℝ} (ht : 0 < t) (h1 : t ≤ 0.102) (hz : |z| ≤ 1) :
    t ^ 2 * (|z| ^ 2 * 0.496) ≤ cos t - (1 - t ^ 2 / 2) * cos (z * t) := by
  have hzt : |z * t| ≤ 1 := by rw [abs_mul, abs_of_pos ht]; nlinarith [abs_nonneg z]
  have b := (abs_le.mp (cos_bound hzt)).2
  have c := one_sub_sq_div_two_le_cos (x := t)
  have t2 : t ^ 2 ≤ 0.0105 := by nlinarith
  have q0 : 0 ≤ 1 - t ^ 2 / 2 := by linarith
  rw [abs_mul, abs_of_pos ht, mul_pow z t, ← sq_abs z] at b
  set a := |z|
  have a0 : 0 ≤ a := abs_nonneg z
  have a2 : a ^ 2 ≤ 1 := pow_le_one₀ a0 hz
  have a4 : (a * t) ^ 4 ≤ a ^ 2 * t ^ 2 * 0.0105 := by
    calc (a * t) ^ 4 = a ^ 2 * t ^ 2 * (a ^ 2 * t ^ 2) := by ring
      _ ≤ a ^ 2 * t ^ 2 * (1 * 0.0105) := by gcongr
      _ = _ := by ring
  have u0 : 0 ≤ a ^ 2 * t ^ 2 := by positivity
  have up : cos (z * t) ≤ 1 - a ^ 2 * t ^ 2 * 0.499 := by linarith
  have := mul_le_mul_of_nonneg_left up q0
  nlinarith [mul_le_mul_of_nonneg_left t2 u0]

theorem cubic {a : ℝ} (h1 : a ≤ 1) : 0 ≤ a ^ 2 * 0.496 - (a * 0.334 + a ^ 3 / 6) + 0.13 := by
  have : a ^ 3 ≤ a ^ 2 := by nlinarith [sq_nonneg a]
  nlinarith [sq_nonneg (a - 1 / 2)]

/-- The bound `L_d(u) ≥ (1 - t²/2) sin u - .13 t³`. -/
theorem chord_ge (hk : 31 ≤ k) {p : ℤ} (h0 : 0 ≤ p) (h1 : p + 2 ≤ k) {x : ℝ} (hx : p ≤ x) (hx2 : x ≤ p + 2) :
    (1 - ang k ^ 2 / 2) * sin (x * ang k) - 0.13 * ang k ^ 3 ≤ chord k p x := by
  have hk5 : 5 ≤ k := by omega
  have ht : 0 < ang k := (Chains.ang_facts hk5).1
  have t1 : ang k ≤ 0.102 := (ang_small (by norm_num) hk).trans (by norm_num)
  obtain ⟨hS, hC, -⟩ := trig_pos hk5
  set z : ℝ := x - p - 1 with hzd
  have hz : |z| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have nn {n : ℤ} (n0 : 0 ≤ n) (n1 : n ≤ k) : 0 ≤ sin (n * ang k) := by
    rw [← cyc_eq hk5 n0 n1]; exact abs_nonneg _
  have l := nn h0 (by omega); have u := nn (n := p + 2) (by omega) h1; have M := nn (n := p + 1) (by omega) (by omega)
  push_cast at u M
  rw [show (p : ℝ) * ang k = (p + 1) * ang k - ang k by ring, sin_sub] at l
  rw [show ((p : ℝ) + 2) * ang k = (p + 1) * ang k + ang k by ring, sin_add] at u
  have split : sin (x * ang k) = sin ((p + 1) * ang k) * cos (z * ang k) + cos ((p + 1) * ang k) * sin (z * ang k) := by
    rw [← sin_add]; congr 1; rw [hzd]; ring
  have B := mid_cos ht t1 z; have A := mid_sin ht t1 hz
  have Cb := abs_cos_le_one ((p + 1) * ang k)
  rw [chord_eq, split]
  generalize sin ((p + 1) * ang k) = S at *; generalize cos ((p + 1) * ang k) = C at *
  have tl : ang k * cos (ang k) ≤ sin (ang k) := by
    have h := le_tan ht.le (by linarith [pi_gt_three])
    rwa [tan_eq_sin_div_cos, le_div_iff₀ hC] at h
  -- `S ≥ |C| t`
  have SC : |C| * ang k ≤ S := by
    have h : |C| * sin (ang k) ≤ S * cos (ang k) := by
      rcases abs_cases C with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
    have := mul_le_mul_of_nonneg_left tl (abs_nonneg C)
    exact le_of_mul_le_mul_right (by linarith) hC
  have k1 := mul_le_mul SC A (by positivity) M
  have k2 : -(|C| * (ang k ^ 3 * (|z| * 0.334 + |z| ^ 3 / 6))) ≤ C * (z * sin (ang k) - (1 - ang k ^ 2 / 2) * sin (z * ang k)) := by
    refine (neg_le_neg ?_).trans (neg_abs_le _)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left B (abs_nonneg C)
  have k3 : 0 ≤ |C| * ang k ^ 3 * (|z| ^ 2 * 0.496 - (|z| * 0.334 + |z| ^ 3 / 6) + 0.13) :=
    mul_nonneg (by positivity) (cubic hz)
  have k4 : |C| * ang k ^ 3 * 0.13 ≤ ang k ^ 3 * 0.13 := by
    have := mul_le_mul_of_nonneg_right Cb (by positivity : 0 ≤ ang k ^ 3 * 0.13); linarith
  linarith

/-! ### Sums -/

theorem sum_tail (m : ℕ) : ∑ d ∈ Ico 1 m, ((m : ℝ) - d) * 1 = m * (m - 1) / 2 := by
  rw [← sum_gaps (fun _ => 1)]
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; simp; ring

theorem sum_weighted (hm : 1 ≤ m) {x R : ℝ} (hx : ((m + 1 : ℕ) : ℝ) * x = π) (hR : ∑ a ∈ range (m + 1), sin (a * x) = R) :
    ∑ d ∈ Ico 1 m, ((m : ℝ) - d) * sin (d * x) = ((m + 1) / 2 - 1) * R := by
  have r : ∑ a ∈ range (m + 1), (a : ℝ) * sin (a * x) = ∑ a ∈ range (m + 1), ((m : ℝ) + 1 - a) * sin (a * x) := by
    rw [sum_range_succ', sum_range_succ' (fun a : ℕ => ((m : ℝ) + 1 - a) * sin (a * x)), ← sum_range_reflect]
    simp only [Nat.cast_zero, zero_mul, sin_zero, mul_zero, add_zero]
    refine sum_congr rfl fun a ha => ?_
    have ha := mem_range.mp ha
    have e : ((m - 1 - a + 1 : ℕ) : ℝ) = m + 1 - (a + 1 : ℕ) := by
      rw [show m - 1 - a + 1 = m - a by omega, Nat.cast_sub ha.le]; push_cast; ring
    rw [e, show ((m : ℝ) + 1 - (a + 1 : ℕ)) * x = π - (a + 1 : ℕ) * x by rw [← hx]; push_cast; ring, sin_pi_sub]
  have s : ∑ a ∈ range (m + 1), ((m : ℝ) + 1 - a) * sin (a * x) = (m + 1) * R - ∑ a ∈ range (m + 1), (a : ℝ) * sin (a * x) := by
    rw [← hR, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun a _ => by ring
  have e : ∑ d ∈ Ico 1 m, ((m : ℝ) - d) * sin (d * x) = ∑ a ∈ range (m + 1), ((m : ℝ) + 1 - a) * sin (a * x) - R := by
    rw [← hR, ← sum_sub_distrib, range_eq_Ico, sum_Ico_succ_top (Nat.zero_le m), sum_eq_sum_Ico_succ_bot (show 0 < m by omega)]
    simp only [Nat.cast_zero, zero_mul, sin_zero, mul_zero, sub_self, zero_add]
    rw [show ((m : ℝ) + 1 - m) * sin (m * x) - sin (m * x) = 0 by ring, add_zero]
    exact sum_congr rfl fun a _ => by ring
  linarith

theorem uniform_le (hk : 31 ≤ k) (hm : 3 ≤ m) (hmk : m + 1 ≤ k) : lowerUniform (ang k) m ≤ lowerRounded k m := by
  have hk5 : 5 ≤ k := by omega
  have ht : 0 < ang k := (Chains.ang_facts hk5).1
  have hkt := Chains.k_ang hk5
  obtain ⟨-, -, hc, -⟩ := trig_pos hk5
  have t1 : ang k ≤ 0.102 := (ang_small (by norm_num) hk).trans (by norm_num)
  set R := cos (π / (m + 1) / 2) / sin (π / (m + 1) / 2) with hR
  have half : 0 < π / (m + 1) / 2 ∧ π / (m + 1) / 2 < π / 2 := by
    refine ⟨by positivity, ?_⟩
    have : π / (m + 1) < π := by
      rw [div_lt_iff₀ (by positivity)]; have : (3 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith [pi_pos]
    linarith
  have hs : 0 < sin (π / (m + 1) / 2) := sin_pos_of_pos_of_lt_pi half.1 (by linarith [pi_pos])
  have hR0 : 0 ≤ R := div_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) half.2.le) hs.le
  have hn : ((m + 1 : ℕ) : ℝ) * (π / (m + 1)) = π := by push_cast; field_simp
  have hsum := sum_weighted (by omega) hn (sum_sin hs.ne' (m + 1) hn)
  have a1 : π / 2 ≤ k * tan (ang k / 2) := by
    have := mul_le_mul_of_nonneg_left (le_tan (by linarith : 0 ≤ ang k / 2) (by linarith [pi_gt_three])) (Nat.cast_nonneg (α := ℝ) k)
    linarith
  have a2 : (m : ℝ) ≤ m / co k := by rw [le_div_iff₀ hc]; have := cos_le_one (ang k / 2); rw [co]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have a3 : (1 - ang k ^ 2 / 6) * R ≤ sin (ang k) / ang k * R := by
    refine mul_le_mul_of_nonneg_right ?_ hR0
    rw [le_div_iff₀ ht]; have := sin_ge_sub_cube ht.le; linarith
  have a4 : ∑ d ∈ Ico 1 m, ((m : ℝ) - d) * ((1 - ang k ^ 2 / 2) * sin (d * (π / (m + 1))) - 0.13 * ang k ^ 3) ≤
      ∑ d ∈ Ico 1 m, ((m : ℝ) - d) * interp k d (d * (π / (m + 1))) := by
    refine sum_le_sum fun d hd => ?_
    obtain ⟨d1, d2⟩ := mem_Ico.mp hd
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (by exact_mod_cast d2.le))
    obtain ⟨b1, b2⟩ := low_bounds (by omega : 0 < m + 1) d (d * k)
    rw [interp_chord (by omega)]
    have hmk' : (m : ℤ) + 1 ≤ k := by exact_mod_cast hmk
    have hd1 : (1 : ℤ) ≤ d := by exact_mod_cast d1
    have hd2 : (d : ℤ) + 1 ≤ m := by exact_mod_cast d2
    have hn' : (0 : ℤ) < m + 1 := by omega
    have hnr : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hk0 : (k : ℝ) ≠ 0 := by have : 0 < k := by omega
                                 positivity
    rw [show (d : ℝ) * (π / (m + 1)) = ((d * k : ℤ) : ℝ) / (m + 1 : ℕ) * ang k by rw [ang]; push_cast; field_simp]
    generalize low (m + 1) d (d * k) = p at *
    refine chord_ge hk ?_ ?_ ?_ ?_
    · push_cast at b2
      have : ((m : ℤ) + 1) * (-1) < (m + 1) * p := by nlinarith
      have := lt_of_mul_lt_mul_left this hn'.le
      omega
    · push_cast at b1
      have : ((m : ℤ) + 1) * (p + 2) ≤ (m + 1) * k := by nlinarith
      exact le_of_mul_le_mul_left this hn'
    · rw [le_div_iff₀ hnr, mul_comm]; exact_mod_cast b1
    · rw [div_le_iff₀ hnr]
      have : ((d * k : ℤ) : ℝ) ≤ (m + 1 : ℕ) * (p : ℝ) + 2 * (m + 1 : ℕ) := by exact_mod_cast b2.le
      linarith
  have a5 : ∑ d ∈ Ico 1 m, ((m : ℝ) - d) * ((1 - ang k ^ 2 / 2) * sin (d * (π / (m + 1))) - 0.13 * ang k ^ 3) =
      (1 - ang k ^ 2 / 2) * (((m + 1) / 2 - 1) * R) - 0.13 * ang k ^ 3 * (m * (m - 1) / 2) := by
    rw [← hsum, ← sum_tail, mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun d _ => by ring
  rw [a5] at a4
  have e : cos (π / (2 * ((m : ℝ) + 1))) / sin (π / (2 * ((m : ℝ) + 1))) = R := by
    rw [hR, show π / (2 * ((m : ℝ) + 1)) = π / (m + 1) / 2 by field_simp]
  rw [lowerUniform, lowerRounded]
  simp only [e]
  linarith

theorem uniform : Target.uniform := fun k m hk ho hm hmk => by
  obtain ⟨h, L, hL, hv⟩ := rounded k m (by omega) ho hm hmk
  exact ⟨h, L, hL, (uniform_le hk hm hmk).trans hv⟩

end OddHulls.B
