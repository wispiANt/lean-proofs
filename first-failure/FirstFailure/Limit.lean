module
public import FirstFailure.Poisson
public import FirstFailure.Defs

@[expose] public section

/-! Normalized falling factorials and the rare omission limit. -/
open Real Filter Finset
open scoped Topology
noncomputable section
namespace FirstFailure

def Scaled (d : ℕ → ℕ) (x : ℝ) := Tendsto (fun n => (d n : ℝ)/n) atTop (𝓝 x)

lemma floorScaled {x : ℝ} (hx : 0 ≤ x) : Scaled (fun n => ⌊x*n⌋₊) x :=
  (tendsto_nat_floor_mul_div_atTop hx).comp tendsto_natCast_atTop_atTop

lemma grows {d : ℕ → ℕ} {x : ℝ} (h : Scaled d x) (hx : 0 < x) : Tendsto d atTop atTop := by
  have e := (show Tendsto (fun n => (d n : ℝ)/n) atTop (𝓝 x) from h).pos_mul_atTop hx
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_atTop.2
  intro k
  filter_upwards [e.eventually (eventually_ge_atTop (k : ℝ)), eventually_gt_atTop 0] with n hn hn'
  change (k : ℝ) ≤ d n / (n : ℝ) * n at hn
  rw [div_mul_cancel₀ _ (by positivity)] at hn
  exact_mod_cast hn

lemma subtractScaled {d : ℕ → ℕ} {x : ℝ} (h : Scaled d x) (hx : 0 < x) (i : ℕ) :
    Scaled (fun n => d n-i) x := by
  have e := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul (i : ℝ)
  rw [mul_zero] at e
  unfold Scaled at *
  have q := h.sub e
  rw [sub_zero] at q
  apply q.congr'
  filter_upwards [(grows h hx).eventually (eventually_ge_atTop i)] with n hn
  simp [Nat.cast_sub hn, sub_mul, div_eq_mul_inv]

def falling (d : ℕ → ℕ) (i n : ℕ) : ℝ := (Nat.descFactorial (d n) i : ℝ)/(n : ℝ)^i

lemma fallingLimit {d : ℕ → ℕ} {x : ℝ} (h : Scaled d x) (hx : 0 < x) (i : ℕ) :
    Tendsto (falling d i) atTop (𝓝 (x^i)) := by
  unfold falling
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ']
    have e := subtractScaled h hx i
    unfold Scaled at e
    simpa [Pi.mul_def, Nat.descFactorial_succ, pow_succ', div_mul_div_comm] using e.mul ih

lemma logLimit : Tendsto (fun n : ℕ => (n : ℝ)*log (1-1/(n : ℝ))) atTop (𝓝 (-1)) := by
  have e : Tendsto (fun n : ℕ => -1/(n : ℝ)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa [div_eq_mul_inv] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.neg
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_ne_zero (by norm_num) (by positivity)
  have q := (((hasDerivAt_log (x := 1) one_ne_zero).tendsto_slope_zero).comp e).neg
  simpa [Function.comp_def, smul_eq_mul, sub_eq_add_neg, div_eq_mul_inv] using q

lemma powLimit {d : ℕ → ℕ} {x : ℝ} (h : Scaled d x) :
    Tendsto (fun n : ℕ => (1-1/(n : ℝ))^(d n)) atTop (𝓝 (exp (-x))) := by
  unfold Scaled at h
  have e := (h.mul logLimit).rexp
  rw [mul_neg_one] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < 1-1/(n : ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr hn')
  simp only [← mul_assoc, div_mul_cancel₀ _ (by linarith : (n : ℝ) ≠ 0),
    exp_nat_mul, exp_log hpos]

def blockSize (a : ℝ) (s n : ℕ) := ⌊a*n⌋₊ + n*s

lemma blockScaled {a : ℝ} (ha : 0 < a) (s : ℕ) : Scaled (blockSize a s) (s+a) := by
  have h := floorScaled ha.le
  unfold Scaled at *
  apply (h.const_add (s : ℝ)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [blockSize,Nat.cast_add,Nat.cast_mul]
  field_simp
  ring

lemma rareLimit {a : ℝ} (ha : 0 < a) (s : ℕ) :
    Tendsto (fun n : ℕ => W n ⌊a*n⌋₊ s (1-1/(n : ℝ))) atTop (𝓝 (F s a)) := by
  rw [Fpoly, poly, mul_sum]
  unfold W
  apply tendsto_finsetSum
  intro i _
  have h := blockScaled ha s
  have q := ((fallingLimit h (by positivity) i).div_const (i.factorial : ℝ)).mul
    (powLimit (subtractScaled h (by positivity) i))
  rw [mul_comm (exp _)]
  apply q.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [falling, blockSize, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    sub_sub_cancel, one_div, inv_pow]
  have hfac : (i.factorial : ℝ) ≠ 0 := by positivity
  simp only [div_eq_mul_inv]
  field_simp

theorem productWitness {h : ℕ} (hh : 2 ≤ h) :
    ∃ (r t : ℕ) (p : ℚ), 3 ≤ r ∧ 1 ≤ t ∧ 0 < p ∧ p < 1-1/(r : ℚ) ∧
      Wins h (fun s => W r t s p) := by
  obtain ⟨a,ha,aw⟩ := poisson hh
  have e := winsEventually (fun s (n : ℕ) => W n ⌊a*n⌋₊ s (1-1/(n : ℝ)))
    (rareLimit ha) aw
  obtain ⟨r,hr,ht,hw⟩ := ((eventually_ge_atTop 3).and
    (((grows (floorScaled ha.le) ha).eventually (eventually_ge_atTop 1)).and e)).exists
  let t := ⌊a*r⌋₊
  let b := 1-1/(r : ℝ)
  have hr' : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have hb : 0 < b := sub_pos.mpr ((div_lt_one (by linarith)).mpr hr')
  have hc (s : ℕ) : Continuous (W r t s) := by unfold W; fun_prop
  have hw' : ∀ᶠ x in 𝓝[<] b, Wins h (fun s => W r t s x) :=
    winsEventually (W r t) (fun s => (hc s).continuousAt.continuousWithinAt) hw
  obtain ⟨u,hu,sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hw'
  obtain ⟨p,hp,hp'⟩ := exists_rat_btwn (max_lt hb hu)
  refine ⟨r,t,p,hr,ht,?_,?_,sub ⟨(max_lt_iff.mp hp).2,hp'⟩⟩
  · exact_mod_cast (max_lt_iff.mp hp).1
  · unfold b at hp'
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    exact hp'

end FirstFailure
