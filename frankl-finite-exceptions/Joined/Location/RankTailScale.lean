module

public import Joined.Location.RankTail

@[expose] public section

namespace Window.Location

open Filter Asymptotics Finset LastTools
open scoped Topology

/-- A log-squared exponential tail is negligible on every power scale. -/
theorem log_square_tail_littleO (P : ℕ → ℝ) (hP : Tendsto P atTop atTop)
    (c q : ℝ) (hc : 0 < c) :
    IsLittleO atTop (fun i => Real.exp (-c*(Real.log (P i))^2)) (fun i => (P i)^(-q)) := by
  have hlog := Real.tendsto_log_atTop.comp hP
  have hinv : Tendsto (fun i => (P i)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hP
  refine IsLittleO.of_bound fun ε hε => ?_
  filter_upwards [hP.eventually_gt_atTop 1, hlog.eventually_ge_atTop ((q+1)/c),
    hinv.eventually_lt_const hε] with i hpi hcq he
  have hp : 0 < P i := zero_lt_one.trans hpi
  have hl : 0 ≤ Real.log (P i) := Real.log_nonneg hpi.le
  change (q+1)/c ≤ Real.log (P i) at hcq
  have hQ := (div_le_iff₀ hc).mp hcq
  have hmul : -c*(Real.log (P i))^2 ≤ (-q-1)*Real.log (P i) := by
    nlinarith only [mul_le_mul_of_nonneg_right hQ hl]
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hp.le _)]
  calc
    _ ≤ Real.exp ((-q-1)*Real.log (P i)) := Real.exp_le_exp.mpr hmul
    _ = (P i)^(-q)*(P i)⁻¹ := by
      rw [show (-q-1)*Real.log (P i) = Real.log (P i)*(-q) + Real.log (P i)*(-1) by ring,
        Real.exp_add,← Real.rpow_def_of_pos hp,← Real.rpow_def_of_pos hp,Real.rpow_neg_one]
    _ ≤ _ := by
      rw [mul_comm ((P i)^(-q))]
      exact mul_le_mul_of_nonneg_right he.le (Real.rpow_nonneg hp.le _)

/-- The central-rank complement in §20.1 has a superpolynomial
probability bound under either width law. -/
theorem prefix_rank_log_tail {L d m K : ℕ} (hd : 0 < d) (hdL : d ≤ L)
    (hm : 0 < m) (hmL : m < L) (P C : ℝ) (hP : 1 ≤ P) (hC : 0 < C)
    (hμ : (d:ℝ)*m/L ≤ C*P^2)
    (hmean : |(d:ℝ)*m/L-K| ≤ P*Real.log P/2) :
    sprob (univ : Row L) d (fun X => P*Real.log P < |(prefixCount m X:ℝ)-K|) ≤
      2*Real.exp (-(min (1/(16*C)) (1/8))*(Real.log P)^2) := by
  let μ := (d:ℝ)*m/L
  let y := P*Real.log P/2
  have hP' := zero_lt_one.trans_le hP
  have hlog : 0 ≤ Real.log P := Real.log_nonneg hP
  have hlogP : Real.log P ≤ P := by linarith [Real.log_le_sub_one_of_pos hP']
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hμ' : 0 < μ := div_pos (mul_pos (by exact_mod_cast hd) (by exact_mod_cast hm))
    (by exact_mod_cast (show 0 < L by omega))
  have htail := prefix_rank_bernstein hd hdL hm hmL y hy
  change sprob _ _ _ ≤ 2*Real.exp (-(1/4:ℝ)*min (y^2/μ) y) at htail
  have hs : sprob (univ : Row L) d (fun X => P*Real.log P < |(prefixCount m X:ℝ)-K|) ≤
      sprob (univ : Row L) d (fun X => y ≤ |(prefixCount m X:ℝ)-μ|) := by
    unfold sprob
    apply smean_mono
    intro X _ _
    by_cases h : P*Real.log P < |(prefixCount m X:ℝ)-K|
    · have ht := abs_sub_le (prefixCount m X:ℝ) μ (K:ℝ)
      have hh : y ≤ |(prefixCount m X:ℝ)-μ| := by dsimp [y,μ] at *; linarith only [h,hmean,ht]
      simp [h,hh]
    · by_cases hh : y ≤ |(prefixCount m X:ℝ)-μ| <;> simp [h,hh]
  refine (hs.trans htail).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  have h₁ : (Real.log P)^2/(4*C) ≤ y^2/μ := by
    have hC' : 0 < C*P^2 := by positivity
    have hh := div_le_div_of_nonneg_left (sq_nonneg y) hμ' hμ
    refine le_trans ?_ hh
    dsimp [y]
    apply le_of_eq
    field_simp
    ring
  have h₂ : (Real.log P)^2/2 ≤ y := by
    dsimp [y]
    nlinarith only [mul_le_mul_of_nonneg_right hlogP hlog]
  have hmin := min_le_min h₁ h₂
  have he : min ((Real.log P)^2/(4*C)) ((Real.log P)^2/2) =
      4 * (min (1/(16*C)) (1/8))*(Real.log P)^2 := by
    rw [show 4 * (min (1/(16*C)) (1/8))*(Real.log P)^2 =
      (4*(Real.log P)^2)*min (1/(16*C)) (1/8) by ring,
      mul_min_of_nonneg _ _ (by positivity)]
    congr 1 <;> ring
  rw [he] at hmin
  linarith only [hmin]

end Window.Location
