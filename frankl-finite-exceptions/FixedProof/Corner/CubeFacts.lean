module

public import FixedProof.Corner.Defs
public import FixedProof.Corner.CubeLogConc
public import FixedProof.Critical.Radius
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section

/-! Theorem 8 (a), (b) for `cubeF` in the form of the shared interface. `cubeF m Q = Critical.cdf Q m`. -/
open MeasureTheory Set Filter Critical ProbabilityTheory
open scoped Topology
namespace Corner
noncomputable section

theorem cubeF_eq (m : ℕ) (Q : ℝ) : cubeF m Q = cdf Q m := by
  funext x
  have i : ∫ u in Q..1, u ^ x * (1 - u) ^ ((m : ℝ) - x - 1) = inc Q (x+1) (m-x) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [dens]
    rw [add_sub_cancel_right]
  unfold cubeF cdf reg beta
  rw [i, show x+1+((m:ℝ)-x) = m+1 by ring]
  generalize inc Q (x+1) (m-x) = I
  generalize Real.Gamma ((m:ℝ)+1) = G
  generalize Real.Gamma (x+1) * Real.Gamma ((m:ℝ)-x) = H
  rw [div_div_eq_mul_div, mul_div_assoc]

theorem rate_cont {m : ℕ} {Q : ℝ} (h0 : 0 < Q) (h1 : Q < 1) : ContinuousOn (rate Q m) (Ioo (-1) (m:ℝ)) := by
  have c := (Cube.log_rate_concave (M := m) h0 h1).continuousOn isOpen_Ioo
  refine (Real.continuous_exp.comp_continuousOn c).congr fun x hx => ?_
  exact (Real.exp_log (rate_pos h0 h1 hx.1 hx.2)).symm

theorem cubeF_mono {m : ℕ} (hm : 1 ≤ m) {Q : ℝ} (h0 : 0 < Q) (h1 : Q < 1) :
    StrictMonoOn (cubeF m Q) (Set.Ioo (-1) m) ∧ ContDiffOn ℝ 1 (cubeF m Q) (Set.Ioo (-1) m) ∧
    ∀ x ∈ Set.Ioo (-1 : ℝ) m, 0 < deriv (cubeF m Q) x := by
  rw [cubeF_eq]
  refine ⟨cdf_strict h0 h1, ?_, fun x hx => rate_pos h0 h1 hx.1 hx.2⟩
  rw [show (1 : WithTop ℕ∞) = 0+1 by rw [zero_add], contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun x hx => (cdf_diff h0 h1 hx.1 hx.2).differentiableWithinAt, by simp, ?_⟩
  exact contDiffOn_zero.mpr (rate_cont h0 h1)

theorem cubeF_logconcave {m : ℕ} (hm : 1 ≤ m) {Q : ℝ} (h0 : 0 < Q) (h1 : Q < 1) :
    ConcaveOn ℝ (Set.Ioo (-1 : ℝ) m) fun x => Real.log (deriv (cubeF m Q) x) := by
  rw [cubeF_eq]; exact Cube.log_rate_concave h0 h1

/-- the reflection `F_Q(x) + F_{1-Q}(m-1-x) = 1` -/
theorem cdf_reflect {M Q x : ℝ} (h0 : 0 < Q) (h1 : Q < 1) (hx0 : -1 < x) (hx : x < M) :
    cdf Q M x = 1 - cdf (1-Q) M (M-1-x) := by
  have ha : 0 < x+1 := by linarith
  have hb : 0 < M-x := by linarith
  have B := beta_pos ha hb
  have e := intervalIntegral.integral_add_adjacent_intervals
    (sub_int ha hb ⟨le_rfl,zero_le_one⟩ ⟨h0.le,h1.le⟩) (upper_int (a := x+1) h0 h1.le hb)
  rw [full ha hb, Cube.low_refl] at e
  unfold cdf reg
  rw [show M-1-x+1 = M-x by ring, show M-(M-1-x) = x+1 by ring, beta_comm' (M-x), eq_sub_iff_add_eq, ← add_div,
    div_eq_one_iff_eq B.ne', ← e, add_comm]
  rfl

theorem quot_contAt {f g : ℝ → ℝ} {x : ℝ} (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h0 : g x ≠ 0) :
    ContinuousAt (fun z => f z / g z) x := hf.div hg h0

theorem cdf_bot {M Q : ℝ} (hM : -1 < M) (h0 : 0 < Q) (h1 : Q < 1) : Tendsto (cdf Q M) (𝓝[>] (-1)) (𝓝 0) := by
  -- `cdf = inc · Γ(M+1) (x+1) / (Γ(x+2) Γ(M-x))`
  have g {y : ℝ} (hy : 0 < y) : ContinuousAt Real.Gamma y := (Real.differentiableAt_Gamma fun m => by
    have : (0:ℝ) ≤ m := m.cast_nonneg; linarith).continuousAt
  have c : ContinuousAt (fun x => inc Q (x+1) (M-x) * (Real.Gamma (M+1) * (x+1) / (Real.Gamma (x+2) * Real.Gamma (M-x)))) (-1) := by
    refine (inc_diff h0 h1 hM).continuousAt.mul (quot_contAt (by fun_prop) (ContinuousAt.mul ?_ ?_) ?_)
    · exact ContinuousAt.comp (g := Real.Gamma) (f := fun x => x+2) (g (by norm_num)) (by fun_prop)
    · exact ContinuousAt.comp (g := Real.Gamma) (f := fun x => M-x) (g (by linarith)) (by fun_prop)
    · exact mul_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne' (Real.Gamma_pos_of_pos (by linarith)).ne'
  have := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (-1)))
  rw [neg_add_cancel, mul_zero, zero_div, mul_zero] at this
  refine this.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hM] with x hx
  have hx1 : 0 < x+1 := by linarith [hx.1]
  have p1 := (Real.Gamma_pos_of_pos hx1).ne'
  have p2 := (Real.Gamma_pos_of_pos (show 0 < M-x by linarith [hx.2])).ne'
  have p3 := (Real.Gamma_pos_of_pos (show 0 < M+1 by linarith)).ne'
  unfold cdf reg beta
  rw [show x+2 = x+1+1 by ring, Real.Gamma_add_one hx1.ne', show x+1+(M-x) = M+1 by ring]
  have := hx1.ne'
  field_simp

theorem cubeF_surj {m : ℕ} (hm : 1 ≤ m) {Q : ℝ} (h0 : 0 < Q) (h1 : Q < 1) {p : ℝ} (p0 : 0 < p) (p1 : p < 1) :
    ∃ x ∈ Set.Ioo (-1 : ℝ) m, cubeF m Q x = p := by
  rw [cubeF_eq]
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hM : (-1:ℝ) < m := by linarith
  obtain ⟨x, hx, hxI⟩ := ((cdf_bot hM h0 h1).eventually (gt_mem_nhds p0)).and (Ioo_mem_nhdsGT hM) |>.exists
  obtain ⟨y, hy, hyI⟩ := ((cdf_bot hM (show 0 < 1-Q by linarith) (by linarith)).eventually
    (gt_mem_nhds (show 0 < 1-p by linarith))).and (Ioo_mem_nhdsGT hM) |>.exists
  have zI : (m:ℝ)-1-y ∈ Ioo (-1:ℝ) m := ⟨by linarith [hyI.2],by linarith [hyI.1]⟩
  have hz : p < cdf Q m (m-1-y) := by
    rw [cdf_reflect h0 h1 zI.1 zI.2, show (m:ℝ)-1-(m-1-y) = y by ring]; linarith
  have lt : x < m-1-y := ((cdf_strict h0 h1).lt_iff_lt hxI zI).mp (hx.trans hz)
  obtain ⟨w, hw, e⟩ := intermediate_value_Icc lt.le ((cdf_cont (M := (m:ℝ)) h0 h1).mono fun w hw =>
    ⟨hxI.1.trans_le hw.1,hw.2.trans_lt zI.2⟩) ⟨hx.le,hz.le⟩
  exact ⟨w, ⟨hxI.1.trans_le hw.1,hw.2.trans_lt zI.2⟩, e⟩

theorem cdf_step {M Q x : ℝ} (h0 : 0 < Q) (h1 : Q < 1) (hx0 : 0 < x) (hx : x < M) :
    cdf Q M x - cdf Q M (x-1) = Real.Gamma (M+1)/(Real.Gamma (x+1)*Real.Gamma (M-x+1)) * Q^x*(1-Q)^(M-x) := by
  have hb : 0 < M-x := by linarith
  have h1' := parts (a := x) (b := M-x) h0 h1.le hb
  have h2 := inc_add (a := x) (b := M-x) h0 h1.le hb
  have g1 := (Real.Gamma_pos_of_pos hx0).ne'
  have g2 := (Real.Gamma_pos_of_pos hb).ne'
  have g3 := (Real.Gamma_pos_of_pos (show 0 < M+1 by linarith)).ne'
  have e1 : inc Q x (M-x+1) = inc Q x (M-x) - inc Q (x+1) (M-x) := by linarith
  have := hx0.ne'; have := hb.ne'
  unfold cdf reg beta
  rw [show M-(x-1) = M-x+1 by ring, sub_add_cancel, show x+1+(M-x) = M+1 by ring, show x+(M-x+1) = M+1 by ring,
    Real.Gamma_add_one hx0.ne', Real.Gamma_add_one hb.ne', e1]
  field_simp
  linear_combination h1'

theorem cubeF_step {m : ℕ} {Q : ℝ} (h0 : 0 < Q) (h1 : Q < 1) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) m) :
    cubeF m Q x - cubeF m Q (x - 1) = gb m x * Q ^ x * (1 - Q) ^ ((m : ℝ) - x) := by
  rw [cubeF_eq]; exact cdf_step h0 h1 hx.1 hx.2

theorem cubeF_nat {m : ℕ} {Q : ℝ} (h0 : 0 < Q) (h1 : Q < 1) {K : ℕ} (hK : K < m) :
    cubeF m Q K = ∑ j ∈ Finset.range (K + 1), (m.choose j : ℝ) * Q ^ j * (1 - Q) ^ (m - j) := by
  induction K with
  | zero =>
    rw [cubeF_eq, Nat.cast_zero, cdf_zero h1 (by exact_mod_cast hK), Real.rpow_natCast]; simp
  | succ K ih =>
    have s := cubeF_step (m := m) h0 h1 (x := ((K+1:ℕ):ℝ)) ⟨by positivity, by exact_mod_cast hK⟩
    rw [Finset.sum_range_succ, ← ih (by omega)]
    rw [show ((K+1:ℕ):ℝ)-1 = K by push_cast; ring] at s
    have e : gb m ((K+1:ℕ):ℝ) = m.choose (K+1) := by
      unfold gb
      rw [← Nat.cast_sub hK.le, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
        Nat.cast_choose ℝ hK.le]
    rw [e, ← Nat.cast_sub hK.le, Real.rpow_natCast, Real.rpow_natCast] at s
    linarith
end
end Corner
