module

public import Mathlib.Tactic.Positivity
public import Joined.WindowMerge.PoolSquareBound

@[expose] public section

namespace WindowMerge

noncomputable section

/-- The exponential moment of the centered, untruncated Poisson count. -/
theorem poisson_centered_exp_hasSum (l t : ℝ) :
    HasSum (fun n : ℕ => poissonMass l n * Real.exp (t * ((n : ℝ) - l)))
      (Real.exp (l * (Real.exp t - 1 - t))) := by
  convert (poisson_weighted_hasSum l (Real.exp t)).mul_right (Real.exp (-t*l)) using 1
  · funext n
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · rw [← Real.exp_add]
    congr 1
    ring

/-- Resetting a count above twice the mean to zero can only decrease its
absolute distance from the mean. The resulting count has the quadratic
Chernoff bound throughout its support. -/
theorem reset_poisson_count_tail (l x : ℝ) (hl : 0 < l) (hx : 0 ≤ x) :
    (∑' n : ℕ, if x ≤ |(if (n : ℝ) ≤ 2*l then (n : ℝ) else 0) - l|
      then poissonMass l n else 0) ≤ 2 * Real.exp (-x^2/(4*l)) := by
  let D (n : ℕ) : ℝ := (if (n : ℝ) ≤ 2*l then (n : ℝ) else 0) - l
  change (∑' n : ℕ, if x ≤ |D n| then poissonMass l n else 0) ≤ _
  by_cases hxl : x ≤ l
  · let t := x/(2*l)
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have ht1 : t ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
    have hmass (n : ℕ) : 0 ≤ poissonMass l n := by unfold poissonMass; positivity
    have hmajor (n : ℕ) : (if x ≤ |D n| then poissonMass l n else 0) ≤
        poissonMass l n * Real.exp (t*((n : ℝ)-l)-t*x) +
        poissonMass l n * Real.exp ((-t)*((n : ℝ)-l)-t*x) := by
      have hpos (u : ℝ) : 0 ≤ poissonMass l n * Real.exp u :=
        mul_nonneg (hmass n) (Real.exp_nonneg _)
      by_cases he : x ≤ |D n|
      · simp only [he, ite_true]
        have hdist : |D n| ≤ |(n : ℝ)-l| := by
          dsimp only [D]
          split
          · exact le_rfl
          · rename_i hn
            rw [zero_sub, abs_neg, abs_of_nonneg hl.le, abs_of_nonneg (by linarith)]
            linarith
        rcases le_abs.mp (he.trans hdist) with hp | hn
        · have h : 0 ≤ t*((n : ℝ)-l)-t*x := by nlinarith [mul_le_mul_of_nonneg_left hp ht]
          have h' := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr h) (hmass n)
          rw [mul_one] at h'
          exact h'.trans (le_add_of_nonneg_right (hpos _))
        · have h : 0 ≤ (-t)*((n : ℝ)-l)-t*x := by
            nlinarith [mul_le_mul_of_nonneg_left hn ht]
          have h' := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr h) (hmass n)
          rw [mul_one] at h'
          exact h'.trans (le_add_of_nonneg_left (hpos _))
      · simp only [he, ite_false]
        exact add_nonneg (hpos _) (hpos _)
    have hsum (u : ℝ) :
        HasSum (fun n : ℕ => poissonMass l n * Real.exp (u*((n : ℝ)-l)-t*x))
          (Real.exp (l*(Real.exp u-1-u)-t*x)) := by
      simpa only [sub_eq_add_neg, Real.exp_add, mul_assoc] using
        (poisson_centered_exp_hasSum l u).mul_right (Real.exp (-(t*x)))
    have hmaj := (hsum t).add (hsum (-t))
    have hnon (n : ℕ) : 0 ≤ (if x ≤ |D n| then poissonMass l n else 0) := by
      split <;> first | exact hmass n | rfl
    have hcompare := (Summable.of_nonneg_of_le hnon hmajor hmaj.summable).tsum_le_tsum
      hmajor hmaj.summable
    rw [hmaj.tsum_eq] at hcompare
    refine hcompare.trans ?_
    have hb (u : ℝ) (hu : |u| = t) :
        Real.exp (l*(Real.exp u-1-u)-t*x) ≤ Real.exp (-x^2/(4*l)) := by
      apply Real.exp_le_exp.mpr
      have hr := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (hu.trans_le ht1))
      have hs : u^2 = t^2 := by rw [← sq_abs u, hu]
      rw [hs] at hr
      refine (sub_le_sub_right (mul_le_mul_of_nonneg_left hr hl.le) _).trans_eq ?_
      dsimp [t]
      field_simp
      <;> ring
    calc
      _ ≤ Real.exp (-x^2/(4*l)) + Real.exp (-x^2/(4*l)) :=
        add_le_add (hb t (abs_of_nonneg ht)) (hb (-t) ((abs_neg _).trans (abs_of_nonneg ht)))
      _ = _ := by ring
  · have hz (n : ℕ) : |D n| ≤ l := by
      dsimp only [D]
      apply abs_le.mpr
      split
      · exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith⟩
      · simp [hl.le]
    have he (n : ℕ) : ¬ x ≤ |D n| := fun hn => hxl (hn.trans (hz n))
    simp only [he, ite_false, tsum_zero]
    positivity

/-- The count fluctuation contributes a Gaussian tail at pool scale once
the squared displacement lies within the §12.3 budget. -/
theorem reset_poisson_displacement_tail (a l s y : ℝ) (ha : 0 < a) (hl : 0 < l)
    (hy : 0 < y) (hbudget : s^2 ≤ l*a) :
    (∑' n : ℕ, if y ≤ |s * ((if (n : ℝ) ≤ 2*l then (n : ℝ) else 0)/l - 1)|
      then poissonMass l n else 0) ≤ 2 * Real.exp (-y^2/(4*a)) := by
  by_cases hs : s = 0
  · simp [hs, not_le.mpr hy, Real.exp_nonneg]
  · let x := y*l/|s|
    have hs0 : 0 < |s| := abs_pos.mpr hs
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have he (z : ℝ) : y ≤ |s*(z/l-1)| ↔ x ≤ |z-l| := by
      have hdiv : z/l-1 = (z-l)/l := by field_simp
      rw [hdiv, abs_mul, abs_div, abs_of_pos hl, ← mul_div_assoc,
        le_div_iff₀ hl, mul_comm |s|]
      dsimp only [x]
      rw [div_le_iff₀ hs0]
    simp_rw [he]
    apply (reset_poisson_count_tail l x hl hx).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hx2 : x^2/l = y^2*l/s^2 := by
      dsimp [x]
      rw [div_pow, mul_pow, sq_abs]
      field_simp
    have h' : y^2/a ≤ x^2/l := by
      rw [hx2]
      apply (div_le_div_iff₀ ha (show 0 < s^2 by positivity)).2
      nlinarith only [mul_le_mul_of_nonneg_left hbudget (sq_nonneg y)]
    linarith [show -x^2/(4*l) = -(x^2/l)/4 by ring,
      show -y^2/(4*a) = -(y^2/a)/4 by ring]

/-- The expectation on the finite reset-count law can be calculated
before truncation by applying the reset map inside the test. -/
theorem reset_count_test_tsum (l : ℝ) (hl : 0 ≤ l) (F : ℕ → ℝ) :
    (∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n * F n.val) =
      ∑' n : ℕ, poissonMass l n * F (if (n : ℝ) ≤ 2*l then n else 0) := by
  let L := ⌊l+l⌋₊+1
  let G (n : ℕ) := if (n : ℝ) ≤ 2*l then poissonMass l n*(F n-F 0) else 0
  have hc (n : ℕ) : n < L ↔ (n : ℝ) ≤ 2*l := by
    rw [← Nat.le_floor_iff (by positivity : 0 ≤ 2*l), two_mul]
    change n < ⌊l+l⌋₊+1 ↔ n ≤ ⌊l+l⌋₊
    omega
  have hz (n : ℕ) (hn : n ∉ Finset.range L) : G n = 0 :=
    ite_eq_right fun h => hn (Finset.mem_range.mpr ((hc n).mpr h))
  have hsG : Summable G := summable_of_ne_finset_zero hz
  have htotal : HasSum (poissonMass l) 1 := by simpa using poisson_weighted_hasSum l 1
  have hid (n : ℕ) : G n + F 0*poissonMass l n =
      poissonMass l n * F (if (n : ℝ) ≤ 2*l then n else 0) := by
    by_cases h : (n : ℝ) ≤ 2*l <;> simp [G,h] <;> ring
  rw [reset_count_expectation]
  simp_rw [← hid]
  rw [hsG.tsum_add (htotal.mul_left (F 0)).summable, (htotal.mul_left (F 0)).tsum_eq, mul_one,
    tsum_eq_sum hz, add_comm (F 0)]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  exact (ite_eq_left ((hc n).mp (Finset.mem_range.mp hn))).symm

/-- Centering the reset count at the untruncated mean costs at most a
factor two in its small-parameter quadratic exponential bound. -/
theorem reset_count_centered_exp (l t : ℝ) (hl : 0 ≤ l) (ht : |t| ≤ 1/6) :
    (∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n * Real.exp (t*((n.val : ℝ)-l))) ≤
      2 * Real.exp (l*t^2) := by
  rw [reset_count_test_tsum l hl (fun n => Real.exp (t*((n : ℝ)-l)))]
  let D (n : ℕ) := if 2*l < (n : ℝ) then poissonMass l n else 0
  have hD (n : ℕ) : 0 ≤ D n := by dsimp [D]; split <;> first | rfl | unfold poissonMass; positivity
  have hD' (n : ℕ) : D n ≤ poissonMass l n := by
    dsimp only [D]
    split
    · rfl
    · unfold poissonMass
      positivity
  have hall : HasSum (poissonMass l) 1 := by simpa using poisson_weighted_hasSum l 1
  have hs := Summable.of_nonneg_of_le hD hD' hall.summable
  have hsumD : (∑' n, D n) ≤ Real.exp (-l/6) := by
    simpa [D] using (poisson_shifted_tail l hl 0).2
  let V (n : ℕ) := poissonMass l n *
    Real.exp (t*(((if (n : ℝ) ≤ 2*l then n else 0 : ℕ) : ℝ)-l))
  let W (n : ℕ) := poissonMass l n * Real.exp (t*((n : ℝ)-l))
  let z := Real.exp (-t*l)
  change (∑' n, V n) ≤ _
  have hn (n : ℕ) : 0 ≤ V n := by unfold V poissonMass; positivity
  have hW (n : ℕ) : 0 ≤ W n := by unfold W poissonMass; positivity
  have hdom (n : ℕ) : V n ≤ W n+z*D n := by
    by_cases h : (n : ℝ) ≤ 2*l
    · simp [V,W,D,z,h,not_lt.mpr h]
    · have he : V n = z*D n := by
        dsimp only [V,z,D]
        simp only [h, lt_of_not_ge h, ite_false, ite_true, Nat.cast_zero, zero_sub, mul_neg, neg_mul]
        exact mul_comm _ _
      rw [he]
      exact le_add_of_nonneg_left (hW n)
  have hw := poisson_centered_exp_hasSum l t
  have hmaj := hw.summable.add (hs.mul_left z)
  have hcmp := (Summable.of_nonneg_of_le hn hdom hmaj).tsum_le_tsum hdom hmaj
  rw [hw.summable.tsum_add (hs.mul_left z), hw.tsum_eq, tsum_mul_left] at hcmp
  have he1 : Real.exp (l*(Real.exp t-1-t)) ≤ Real.exp (l*t^2) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (Real.abs_exp_sub_one_sub_id_le (ht.trans (by norm_num)))) hl)
  have he2 : z*(∑' n, D n) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hsumD (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add, Real.exp_le_one_iff]
    have h := (le_abs_self (-t)).trans ((abs_neg t).trans_le ht)
    nlinarith only [mul_le_mul_of_nonneg_right h hl]
  linarith only [hcmp,he1,he2,Real.one_le_exp_iff.mpr (mul_nonneg hl (sq_nonneg t))]

end

end WindowMerge
