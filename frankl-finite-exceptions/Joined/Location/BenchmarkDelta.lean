module

public import Joined.Location.BenchmarkScale

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

noncomputable def benchmarkStddev (a : Parameters) (K : ℕ) : ℝ :=
  prefixNormalizer a.n a.d (width a K) * Real.sqrt (1 - a.p)

noncomputable def benchmarkCountDeficit (a : Parameters) (K : ℕ) : ℝ :=
  a.p * width a K - K

/-- The sampling fraction vanishes because r tends to infinity while rp
is bounded by 1 + θ. -/
theorem location_sampling_rate_tendsto {s : Sequence} (hs : s.Base) :
    Tendsto (fun i => (s.params i).p) atTop (𝓝 0) := by
  have hR : Tendsto (fun i => ((s.params i).r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.1
  have hUpper : Tendsto (fun i => 2 / ((s.params i).r : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hR.inv_tendsto_atTop.const_mul (2 : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    ?_ hUpper
  filter_upwards [hs.2.2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with i hi
  have hB := hs.1 i
  have hRPos : (0 : ℝ) < (s.params i).r := by exact_mod_cast ((by decide : 0 < 3).trans_le hB.1.1)
  apply (le_div_iff₀ hRPos).2
  have hrate := rate_bound hB.1 hB.2.2.1
  nlinarith only [hrate.2.1, hrate.2.2.2, hi]

/-- The count deficit is exact at every pure width. -/
theorem benchmark_count_deficit_identity {a : Parameters} (ha : a.Valid) (K : ℕ) :
    benchmarkCountDeficit a K = a.lam + a.U * ((width a K : ℝ) / a.n) := by
  have hr : (a.r : ℝ) ≠ 0 := by exact_mod_cast ((by decide : 0 < 3).trans_le ha.1).ne'
  have hn : (a.n : ℝ) ≠ 0 := by
    have h : 0 < a.n := lt_of_lt_of_le
      ((show 0 < a.t from ha.2.1).trans_le (Nat.le_add_right ..)) ha.2.2
    exact_mod_cast h.ne'
  have hu : (a.u : ℝ) = (a.r : ℝ) * a.d - a.n := by simp [Parameters.u]
  unfold benchmarkCountDeficit Parameters.p width Parameters.lam Parameters.U
  rw [hu]
  push_cast
  field_simp
  ring

/-- The finite population correction to the benchmark standard deviation
tends to one. -/
theorem benchmark_stddev_correction {s : Sequence} {K : ℕ → ℕ}
    (hs : s.Base) (hCase : LocationCase s) (hLoc : LocationWidths s K) :
    Tendsto (fun i =>
      let a := s.params i
      let x := (width a (K i) : ℝ) / a.n
      Real.sqrt ((a.d : ℝ) * x * (1 - x)) / benchmarkStddev a (K i)) atTop (𝓝 1) := by
  let a := s.params
  let f i := (a i).p
  let n i := ((a i).n : ℝ)
  have hNt : Tendsto n atTop atTop := by
    apply tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.comp
      (location_rank_tendsto hs hCase hLoc))
    filter_upwards [hLoc.1] with i hp
    change (K i : ℝ) ≤ ((a i).n : ℝ)
    exact_mod_cast hp.1.trans ((Nat.le_add_left (a i).d (a i).t).trans (hs.1 i).1.2.2)
  have hInv : Tendsto (fun i => 1 / n i) atTop (𝓝 0) := by
    simpa only [one_div, Pi.inv_def] using hNt.inv_tendsto_atTop
  have hp : Tendsto f atTop (𝓝 0) := location_sampling_rate_tendsto hs
  have hNorm : Tendsto (fun i => Real.sqrt ((1 - 1 / n i) / (1 - f i))) atTop (𝓝 1) := by
    have hA := tendsto_const_nhds.sub hInv (f := fun _ : ℕ => (1 : ℝ))
    have hB := tendsto_const_nhds.sub hp (f := fun _ : ℕ => (1 : ℝ))
    have h := (hA.div hB (by norm_num)).sqrt
    simpa only [Pi.sub_def, Pi.div_def, sub_zero, div_one, Real.sqrt_one] using h
  apply hNorm.congr'
  have hK := (location_rank_tendsto hs hCase hLoc).eventually_ge_atTop 1
  filter_upwards [hLoc.1, hK, hp.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with i hL hK hp₁
  let b := a i
  let m := width b (K i)
  have ht : 0 < b.t := (hs.1 i).1.2.1
  have hd : 0 < b.d := (show 0 < K i from hK).trans_le hL.1
  have hm : 0 < m := ht.trans_le (Nat.le_add_right ..)
  have hmn : m < b.n := hL.2
  have hn : (1 : ℝ) < b.n := by exact_mod_cast (lt_of_le_of_lt hm hmn)
  have hx : 0 < 1 - (m : ℝ) / b.n :=
    sub_pos.mpr ((div_lt_one (by linarith)).mpr (by exact_mod_cast hmn))
  have hp' : 0 < 1 - b.p := sub_pos.mpr hp₁
  have hv : 0 < (b.d : ℝ) * (m * (1 - (m : ℝ) / b.n)) := by positivity
  change Real.sqrt ((1 - 1 / (b.n : ℝ)) / (1 - b.p)) =
    Real.sqrt ((b.d : ℝ) * ((m : ℝ) / b.n) * (1 - (m : ℝ) / b.n)) /
      (prefixNormalizer b.n b.d m * Real.sqrt (1 - b.p))
  unfold prefixNormalizer
  change _ = _ / (_ * Real.sqrt (1 - (b.d : ℝ) / b.n))
  change _ = _ / (_ * Real.sqrt (1 - b.p))
  rw [← Real.sqrt_mul (div_nonneg hv.le (by linarith)), ← Real.sqrt_div (by positivity)]
  congr 1
  have hn0 : (b.n : ℝ) ≠ 0 := by positivity
  have hn1 : (b.n : ℝ) - 1 ≠ 0 := (sub_pos.mpr hn).ne'
  have hmn' : (b.n : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn.ne')
  field_simp [hv.ne', hn0, hn1, hp'.ne', hmn']

/-- The uncorrected deficit differs from the benchmark numerator by the
bounded midpoint and skew correction. For diverging λ this is negligible. -/
theorem benchmark_delta_count_ratio {s : Sequence} {K : ℕ → ℕ}
    (hs : s.Base) (hCase : CaseDelta s) (hLoc : LocationWidths s K) (E : ℝ) :
    Tendsto (fun i =>
      (benchmarkCountDeficit (s.params i) (K i) + E) /
        (benchmarkStddev (s.params i) (K i) * (s.params i).locationZ)) atTop (𝓝 1) := by
  let a := s.params
  let m i := width (a i) (K i)
  let x i := (m i : ℝ) / (a i).n
  let num i := (a i).locationA * (1 - x i) + (a i).locationB * x i
  let sd i := Real.sqrt ((a i).d * x i * (1 - x i))
  have hobj := location_benchmark_objective hs (Or.inr hCase) hLoc
  have hσ := benchmark_stddev_correction hs (Or.inr hCase) hLoc
  have hprod : Tendsto (fun i =>
      (num i / sd i / (a i).locationZ) * (sd i / benchmarkStddev (a i) (K i))) atTop (𝓝 1) := by
    simpa only [Pi.mul_def, mul_one] using hobj.mul hσ
  have hnum (i : ℕ) : num i = benchmarkCountDeficit (a i) (K i) - 2/3 + x i / 3 := by
    rw [benchmark_count_deficit_identity (hs.1 i).1]
    dsimp [num, Parameters.locationA, Parameters.locationB, x, m]
    ring
  have hnumTop : Tendsto num atTop atTop := by
    refine tendsto_atTop.2 fun R => ?_
    filter_upwards [hCase.1.eventually_ge_atTop (R + 2/3)] with i hR
    have hU : 0 ≤ (a i).U := div_nonneg (by exact_mod_cast (hs.1 i).2.2.1) (Nat.cast_nonneg _)
    have hx : 0 ≤ x i := by dsimp [x]; positivity
    rw [hnum, benchmark_count_deficit_identity (hs.1 i).1]
    change _ ≤ (a i).lam + (a i).U * x i - 2/3 + x i/3
    linarith only [mul_nonneg hU hx, hx, hR]
  have hres : Tendsto (fun i => (2/3 + E - x i / 3) / num i) atTop (𝓝 0) := by
    have ht : Tendsto (fun i => (1 + |E|) * (num i)⁻¹) atTop (𝓝 0) := by
      simpa only [Pi.inv_def, mul_zero] using hnumTop.inv_tendsto_atTop.const_mul (1 + |E|)
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hLoc.1, hnumTop.eventually_gt_atTop 0, ht.eventually (gt_mem_nhds hε)]
      with i hp hn hsmall
    have hx₀ : 0 ≤ x i := by dsimp [x]; positivity
    have hx₁ : x i ≤ 1 := by
      apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
      exact_mod_cast hp.2.le
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn]
    apply lt_of_le_of_lt _ hsmall
    rw [← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ hn.le
    apply abs_le.mpr
    constructor <;> linarith only [hx₀, hx₁, le_abs_self E, neg_abs_le E]
  have h := (tendsto_const_nhds.add hres (f := fun _ : ℕ => (1 : ℝ))).mul hprod
  simp only [add_zero, mul_one] at h
  apply h.congr'
  have hK := (location_rank_tendsto hs (Or.inr hCase) hLoc).eventually_ge_atTop 1
  filter_upwards [hLoc.1, hnumTop.eventually_gt_atTop 0, hK] with i hp hn hk
  have hdn : 0 < (a i).d := (show 0 < K i from hk).trans_le hp.1
  have hm : 0 < m i := (show 0 < (a i).t from (hs.1 i).1.2.1).trans_le (Nat.le_add_right ..)
  have hN : (0 : ℝ) < (a i).n := by exact_mod_cast (hm.trans hp.2)
  have hxm : 0 < x i := div_pos (by exact_mod_cast hm) hN
  have hxp : 0 < 1 - x i := sub_pos.mpr ((div_lt_one hN).mpr (by exact_mod_cast hp.2))
  have hsd : 0 < sd i := Real.sqrt_pos.mpr
    (mul_pos (mul_pos (by exact_mod_cast hdn) hxm) hxp)
  have hF : benchmarkCountDeficit (a i) (K i) + E = num i + (2/3 + E - x i/3) := by
    rw [hnum]; ring
  change (1 + (2/3 + E - x i / 3) / num i) *
      (num i / sd i / (a i).locationZ * (sd i / benchmarkStddev (a i) (K i))) = _
  have h₁ : 1 + (2/3 + E - x i/3) / num i =
      (num i + (2/3 + E - x i/3)) / num i := by
    field_simp
  have h₂ : num i / sd i / (a i).locationZ * (sd i / benchmarkStddev (a i) (K i)) =
      num i / (benchmarkStddev (a i) (K i) * (a i).locationZ) := by
    rw [div_div, div_mul_div_comm, show sd i * (a i).locationZ * benchmarkStddev (a i) (K i) =
      (benchmarkStddev (a i) (K i) * (a i).locationZ) * sd i by ring]
    exact mul_div_mul_right _ _ hsd.ne'
  rw [hF, h₁, h₂, div_mul_div_comm, mul_comm (num i) (benchmarkStddev (a i) (K i) * (a i).locationZ)]
  exact mul_div_mul_right _ _ hn.ne'

private theorem benchmark_density_of_dominance (a : Parameters) (K : ℕ) (D : Family a.n)
    (hd : Admissible a D) (hD : DominatesBlocks a D) (hm : width a K ≤ a.n) :
    density (slice a.n a.d) (fun X => (prefixCount (width a K) X : ℝ) ≤ K) ≤
      expectation (slice a.n a.d) (familyTest D) := by
  classical
  have hfilter : (slice a.n a.d).filter (fun X => X ∈ D) = D := by
    ext X
    simp only [mem_filter, mem_slice]
    exact ⟨And.right, fun h => ⟨hd.1 X h, h⟩⟩
  unfold density expectation familyTest
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hfilter]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have heq : (slice a.n a.d).filter (fun X => (prefixCount (width a K) X : ℝ) ≤ K) =
      block a K := by ext X; simp [block]
  rw [heq]
  exact_mod_cast hD K hm

/-- A lower bound for the block benchmark with a constant count error.
The count error becomes negligible precisely in the diverging-λ regime. -/
theorem benchmark_normal_lower (hCLT : Stmt_2_13a) :
    ∃ E : ℝ, 0 < E ∧ ∀ (a : Parameters) (K : ℕ), a.Valid →
      0 < a.d → 2 * a.d ≤ a.n → width a K < a.n →
      0 ≤ benchmarkCountDeficit a K →
      ∀ D : Family a.n, Admissible a D → DominatesBlocks a D →
      -(benchmarkCountDeficit a K + E) / benchmarkStddev a K ≤
        Real.sqrt (2 * Real.pi) * (expectation (slice a.n a.d) (familyTest D) - 1/2) := by
  classical
  obtain ⟨C, hC, hCLT⟩ := prefix_count_normal hCLT
  let S := Real.sqrt (2 * Real.pi)
  have hS : 0 < S := by dsimp [S]; positivity
  refine ⟨S * C, mul_pos hS hC, ?_⟩
  intro a K ha hd hD hm hdef D hAdm hDom
  let m := width a K
  let σ := prefixNormalizer a.n a.d m
  let τ := benchmarkStddev a K
  let μ := a.p * m
  let c := (K : ℝ)
  let prob := density (slice a.n a.d) (fun X => (prefixCount m X : ℝ) ≤ c)
  have ht : 0 < a.t := ha.2.1
  have hm₀ : 0 < m := ht.trans_le (Nat.le_add_right ..)
  have hn₀ : 1 < a.n := lt_of_le_of_lt hm₀ hm
  have hn : (1 : ℝ) < a.n := by exact_mod_cast hn₀
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm₀
  have hx : 0 < 1 - (m : ℝ) / a.n :=
    sub_pos.mpr ((div_lt_one (by linarith only [hn])).2 (by exact_mod_cast hm))
  have hp₀ : 0 ≤ a.p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hp₁ : a.p ≤ 1/2 := by
    apply (div_le_iff₀ (by linarith only [hn])).2
    have h := (show 2 * (a.d : ℝ) ≤ (a.n : ℝ) by exact_mod_cast hD)
    linarith only [h]
  have hσ : 0 < σ := by
    unfold σ prefixNormalizer
    exact Real.sqrt_pos.mpr
      (div_pos (mul_pos (by exact_mod_cast hd) (mul_pos hm' hx)) (sub_pos.mpr hn))
  have hτ : 0 < τ := mul_pos hσ (Real.sqrt_pos.mpr (by linarith only [hp₁]))
  have hr : τ ≤ σ := by
    have h : Real.sqrt (1 - a.p) ≤ 1 := Real.sqrt_le_one.mpr (by linarith only [hp₀])
    exact mul_le_of_le_one_right hσ.le h
  have hμ : μ = (a.d : ℝ) * (m / (a.n : ℝ)) := by dsimp [μ, Parameters.p]; ring
  have hp : |prob - normalCDF ((c - μ) / τ)| ≤ C / σ := by
    rw [hμ]
    exact hCLT a.n a.d m hd hD hm₀ hm c
  have hdef' : 0 ≤ μ - c := hdef
  have harg : (c - μ) / τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hdef']) hτ.le
  have hTang := normal_cdf_lower_tangent harg
  have he : S * (C / σ) ≤ (S * C) / τ := by
    simp only [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (mul_nonneg hS.le hC.le) hτ hr
  have hL := mul_le_mul_of_nonneg_left (abs_le.mp hp).1 hS.le
  have hdens := mul_le_mul_of_nonneg_left (benchmark_density_of_dominance a K D hAdm hDom hm.le) hS.le
  change S * prob ≤ _ at hdens
  change -(μ - c + S * C) / τ ≤ _
  rw [neg_div, add_div, ← neg_sub, neg_div]
  linarith only [hTang, hL, he, hdens]

/-- Lemma 19.2 in case Δ∞. The normal approximation costs only a bounded
shift of the rank cutoff, which the diverging count deficit absorbs. -/
theorem benchmark_case_delta (s : Sequence) (hs : s.Base) (hCase : CaseDelta s)
    (K : ℕ → ℕ) (hLoc : LocationWidths s K) :
    ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop,
      -(1 + e) * (s.params i).locationZ ≤ Real.sqrt (2 * Real.pi) *
        (expectation (slice (s.params i).n (s.params i).d) (familyTest (s.family i)) - 1/2) := by
  obtain ⟨E, hE, hBench⟩ := benchmark_normal_lower WindowCompare.permutation_bound
  intro e he
  have hsqrt := (benchmark_delta_count_ratio hs hCase hLoc E).eventually
    (gt_mem_nhds (show (1 : ℝ) < 1 + e by linarith))
  have hK := (location_rank_tendsto hs (Or.inr hCase) hLoc).eventually_ge_atTop 1
  have hP := (location_sampling_rate_tendsto hs).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))
  filter_upwards [hLoc.1, hK, hP, hsqrt, location_prefix_mean hs (Or.inr hCase) hLoc,
    location_parameters_positive hs (Or.inr hCase)] with i hp hk hpi hr hm hAB
  let a := s.params i
  have hb := hs.1 i
  have hd : 0 < a.d := (show 0 < K i from hk).trans_le hp.1
  have hn : (0 : ℝ) < a.n := by exact_mod_cast (show 0 < a.n from (Nat.zero_le _).trans_lt hp.2)
  have hp₂ : 2 * a.d ≤ a.n := by
    have h := (div_lt_iff₀ hn).mp hpi
    exact_mod_cast (show (2 : ℝ) * a.d ≤ a.n by linarith only [h])
  have ht : 0 < a.t := hb.1.2.1
  have hm₀ : 0 < width a (K i) := ht.trans_le (Nat.le_add_right ..)
  have hσ : 0 < prefixNormalizer a.n a.d (width a (K i)) := by
    unfold prefixNormalizer
    have hn₁ : (1 : ℝ) < a.n := by exact_mod_cast (lt_of_le_of_lt hm₀ hp.2)
    have hpart : 0 < 1 - (width a (K i) : ℝ) / a.n :=
      sub_pos.mpr ((div_lt_one hn).mpr (by exact_mod_cast hp.2))
    exact Real.sqrt_pos.mpr (div_pos (mul_pos (by exact_mod_cast hd)
      (mul_pos (by exact_mod_cast hm₀) hpart)) (sub_pos.mpr hn₁))
  have hτ : 0 < benchmarkStddev a (K i) :=
    mul_pos hσ (Real.sqrt_pos.mpr (sub_pos.mpr (hpi.trans (by norm_num))))
  have hz : 0 < a.locationZ := by
    unfold Parameters.locationZ
    have hb' := hAB.1.trans_le hAB.2
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos (mul_pos hAB.1 hb') (by exact_mod_cast hd)))
  have hdef : 0 ≤ benchmarkCountDeficit a (K i) := sub_nonneg.mpr hm.2.1
  have h := hBench a (K i) hb.1 hd hp₂ hp.2 hdef (s.family i) hb.2.2.2.2.2.1 hb.2.2.2.2.2.2
  have hR := (div_lt_iff₀ (mul_pos hτ hz)).1 hr
  apply le_trans _ h
  apply (le_div_iff₀ hτ).2
  nlinarith only [hR]

end Window.Location
