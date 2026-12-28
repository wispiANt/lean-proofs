module

public import Chord.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! The Poisson benchmark in §6 is attained and strictly decreases with t/r. -/

open Filter Finset
open scoped Topology

namespace Bounded45

private theorem poissonTail_nonneg (K : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ Chord.poisCDF K a := by
  unfold Chord.poisCDF
  positivity

private theorem poissonTail_geometric (K : ℕ) {c lam : ℝ} (hc : 1 < c) (hlam : 0 ≤ lam) :
    Chord.poisCDF K (c * (K + lam)) ≤ Real.exp (K * (Real.log c + 1 - c)) := by
  have hc₀ : 0 < c := by linarith
  have hb : 0 ≤ (K : ℝ) + lam := by positivity
  unfold Chord.poisCDF
  calc
    _ ≤ Real.exp (-(c * (K + lam))) *
        (c ^ K * ∑ j ∈ range (K + 1), ((K : ℝ) + lam) ^ j / (j.factorial : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      rw [mul_pow, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hc.le (Nat.le_of_lt_succ (mem_range.mp hj)))
        (div_nonneg (pow_nonneg hb _) (by positivity))
    _ ≤ Real.exp (-(c * (K + lam))) * (c ^ K * Real.exp (K + lam)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hb _) (pow_nonneg hc₀.le _))
        (Real.exp_nonneg _)
    _ = Real.exp (-(c * (K + lam)) + (K * Real.log c + (K + lam))) := by
      rw [Real.exp_add (-(c * (K + lam))), Real.exp_add ((K : ℝ) * Real.log c),
        Real.exp_nat_mul, Real.exp_log hc₀]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

theorem poissonTail_tendsto_zero {c lam : ℝ} (hc : 1 < c) (hlam : 0 ≤ lam) :
    Tendsto (fun K : ℕ => Chord.poisCDF K (c * (K + lam))) atTop (𝓝 0) := by
  have hc₀ : 0 < c := by linarith
  have hlog : Real.log c + 1 - c < 0 := by
    have := Real.log_lt_sub_one_of_pos hc₀ hc.ne'
    linarith
  have htop : Tendsto (fun K : ℕ => (K : ℝ) * (Real.log c + 1 - c)) atTop atBot :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const_of_neg hlog
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (Real.tendsto_exp_atBot.comp htop)
    (fun K => poissonTail_nonneg K (by positivity))
    (fun K => poissonTail_geometric K hc hlam)

theorem poissonBenchmark_attained {c lam : ℝ} (hc : 1 < c) (hlam : 0 ≤ lam) :
    ∃ K : ℕ, Chord.Vinf c lam = Chord.poisCDF K (c * (K + lam)) := by
  let f (K : ℕ) := Chord.poisCDF K (c * (K + lam))
  have hp : 0 < f 0 := by simpa [f, Chord.poisCDF] using Real.exp_pos (-(c * lam))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((poissonTail_tendsto_zero hc hlam).eventually_lt_const hp)
  have hn : (range (N + 1)).Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨K, hK, hbest⟩ := exists_max_image (range (N + 1)) f hn
  have hle (j : ℕ) : f j ≤ f K := by
    by_cases hj : j ≤ N
    · exact hbest j (mem_range.mpr (Nat.lt_succ_of_le hj))
    · exact (hN j (by omega)).le.trans (hbest 0 (mem_range.mpr (Nat.succ_pos _)))
  have hbd : BddAbove (Set.range f) := ⟨f K, Set.forall_mem_range.mpr hle⟩
  exact ⟨K, le_antisymm (ciSup_le hle) (le_ciSup hbd K)⟩

private theorem hasDerivAt_poissonTail (K : ℕ) (x : ℝ) :
    HasDerivAt (Chord.poisCDF K) (-(Real.exp (-x) * x ^ K / (K.factorial : ℝ))) x := by
  have hExp : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  induction K with
  | zero =>
      have hfun : Chord.poisCDF 0 = fun y => Real.exp (-y) := by
        funext y
        simp [Chord.poisCDF]
      rw [hfun]
      simpa using hExp
  | succ K ih =>
      have hpow := (hasDerivAt_pow (K + 1) x).div_const ((K + 1).factorial : ℝ)
      have hterm := hExp.mul hpow
      have hfun : Chord.poisCDF (K + 1) =
          fun y => Chord.poisCDF K y + Real.exp (-y) * (y ^ (K + 1) / ((K + 1).factorial : ℝ)) := by
        funext y
        simp only [Chord.poisCDF, sum_range_succ, mul_add]
      rw [hfun]
      convert ih.add hterm using 1
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
      ring

theorem poissonTail_strictAntiOn (K : ℕ) : StrictAntiOn (Chord.poisCDF K) (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) (fun x _ => (hasDerivAt_poissonTail K x).continuousAt.continuousWithinAt)
  intro x hx
  have hx' : 0 < x := by simpa only [interior_Ioi, Set.mem_Ioi] using hx
  rw [(hasDerivAt_poissonTail K x).deriv]
  exact neg_lt_zero.mpr (div_pos (mul_pos (Real.exp_pos _) (pow_pos hx' _)) (by positivity))

theorem poissonBenchmark_strictAntiOn {c : ℝ} (hc : 1 < c) :
    StrictAntiOn (Chord.Vinf c) (Set.Ioi 0) := by
  intro u hu v hv huv
  have hu' : 0 < u := hu
  have hv' : 0 < v := hv
  obtain ⟨K, hK⟩ := poissonBenchmark_attained hc hv'.le
  have hbd : BddAbove (Set.range fun j : ℕ => Chord.poisCDF j (c * (j + u))) := by
    refine ⟨1, Set.forall_mem_range.mpr fun j => ?_⟩
    exact (poissonTail_geometric j hc hu'.le).trans
      (Real.exp_le_one_iff.mpr (by
        have := Real.log_lt_sub_one_of_pos (show 0 < c by linarith) hc.ne'
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)))
  rw [hK]
  refine lt_of_lt_of_le (poissonTail_strictAntiOn K ?_ ?_ ?_) (le_ciSup hbd K)
  · change 0 < c * (K + u : ℝ)
    positivity
  · change 0 < c * (K + v : ℝ)
    positivity
  · gcongr

end Bounded45
