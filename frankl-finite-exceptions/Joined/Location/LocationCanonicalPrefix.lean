module

public import Joined.Location.LocationClippedReferenceFit
public import Joined.Location.LocationRankNormal
public import Joined.Location.LocationStageGeometry
public import Joined.Location.PrefixCountTransfer

@[expose] public section

namespace Window.Location

open Filter Finset LastTools
open scoped Topology

theorem normalized_negative_prefix_centered {L m : ℕ} (hL : 0 < L) (hm : m ≤ L) (r : ℝ) :
    ∑ x,normalizedNegativePrefix L m r x = 0 := by
  unfold normalizedNegativePrefix
  rw [← mul_sum,prefix_coeff_centered hL hm,mul_zero]

/-- The canonical negative prefix score tests the rank against its
own mean on a uniform homogeneous slice. -/
theorem normalized_negative_prefix_test {L d m : ℕ} (hm : 0 < m) (hmL : m < L)
    {r : ℝ} (hr : 0 < r) (X : Row L) (hX : X ∈ slice L d) :
    halfspaceScore (normalizedNegativePrefix L m r) X =
      if (prefixCount m X:ℝ) ≤ (d:ℝ)/L*m then 1 else 0 := by
  have hL : (0:ℝ) < L := by exact_mod_cast (hm.trans hmL)
  have hV : 0 < (m:ℝ)*(1-(m:ℝ)/L) := mul_pos (by exact_mod_cast hm)
    (sub_pos.mpr ((div_lt_one hL).2 (by exact_mod_cast hmL)))
  let c := √r/√((m:ℝ)*(1-(m:ℝ)/L))
  have hc : 0 < c := div_pos (Real.sqrt_pos.mpr hr) (Real.sqrt_pos.mpr hV)
  have he : score (normalizedNegativePrefix L m r) X = -c*((prefixCount m X:ℝ)-(d:ℝ)/L*m) := by
    unfold score normalizedNegativePrefix
    rw [← mul_sum]
    change _ = _
    rw [show (∑ x ∈ X,prefixCoeff L m x) = score (prefixCoeff L m) X from rfl,score_prefix_coeff hX]
    ring
  unfold halfspaceScore
  have hIff : 0 ≤ -c*((prefixCount m X:ℝ)-(d:ℝ)/L*m) ↔ (prefixCount m X:ℝ) ≤ (d:ℝ)/L*m := by
    rw [neg_mul,neg_nonneg]
    constructor
    · intro h
      by_contra! he
      exact (not_le_of_gt (mul_pos hc (sub_pos.mpr he))) h
    · intro h
      exact mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr h)
  simp only [he,hIff]

/-- The normalized homogeneous test at the canonical prefix pulls
back to the block test on the original slice. -/
theorem location_canonical_prefix_pullback {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    Tendsto (fun i => let a := s.params i
      let e := normalizedNegativePrefix (a.r*a.d) (width a (K i)) a.r
      testDistance a.d (insertionTest (halfspaceScore e)) (familyTest (block a (K i))))
      atTop (𝓝 0) := by
  let P i := (Split.pure (s.params i) (K i)).P
  let m i := width (s.params i) (K i)
  let μ i := ((s.params i).d:ℝ)/(((s.params i).r*(s.params i).d:ℕ):ℝ)*m i
  let G i := (s.params i).p*m i-μ i
  have hP : Tendsto P atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (location_rank_tendsto hs hCase hLoc))
  have hLam := location_lambda_div_root_rank hs hCase hLoc
  have hLam₂ := location_lambda_power_div_rank_power hs hCase hLoc 2 1 (by norm_num) zero_lt_one
  simp only [Real.rpow_one, Real.rpow_two] at hLam₂
  have hθP : Tendsto (fun i => (s.params i).θ*P i) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun i => mul_nonneg (Sequence.theta_pos hs i).le (Real.sqrt_nonneg _)) ?_
      (by simpa only [mul_zero] using hLam₂.const_mul 3600)
    filter_upwards [benchmark_mesh_error_sq hs hCase,location_benchmark_le_lambda_per_rank hs hCase hLoc,
      (location_benchmark_scale_limit hs hCase).2,hP.eventually_gt_atTop 0] with i hθ hz hZ hp
    have hp' : 0 < P i := hp
    have hz' : (s.params i).locationZ ≤ 3*(s.params i).lam/P i := hz
    have hsQ := (sq_le_sq₀ hZ.le (hZ.le.trans hz')).2 hz'
    have he := mul_le_mul_of_nonneg_right (hθ.trans (mul_le_mul_of_nonneg_left hsQ (by norm_num))) hp'.le
    refine he.trans_eq ?_
    change 400*(3*(s.params i).lam/P i)^2*P i = 3600*((s.params i).lam^2/P i)
    field_simp
    ring
  have hGeom : ∀ᶠ i in atTop, 0 ≤ G i ∧ G i ≤ 2*(K i:ℝ)*(s.params i).θ := by
    filter_upwards [location_prefix_mean hs hCase hLoc,hP.eventually_ge_atTop 3,
      hLam.eventually_lt_const (show (0:ℝ) < 1 by norm_num),
      (parameter_growth hs).2.eventually_gt_atTop 0] with i hi hP hLam hd
    let a := s.params i
    let L := a.r*a.d
    have hNL : a.n ≤ L := by exact_mod_cast sub_nonneg.mp (hs.1 i).2.2.1
    have hN : (0:ℝ) < a.n := by
      have h : a.t+a.d ≤ a.n := (hs.1 i).1.2.2
      have hd' : 0 < a.d := hd
      exact_mod_cast (show 0 < a.n by omega)
    have hL : (0:ℝ) < L := by exact_mod_cast (show 0 < a.n from by exact_mod_cast hN).trans_le hNL
    have hNL' : (a.n:ℝ) ≤ L := by exact_mod_cast hNL
    have hGap := (location_stage_width_bound hs i a.n (Nat.sub_le _ _) hNL).1
    rw [Nat.cast_sub hNL] at hGap
    have hRatio : ((L:ℝ)-a.n)/L ≤ a.θ :=
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hNL') hN hNL').trans hGap
    have he : G i = a.p*m i*(((L:ℝ)-a.n)/L) := by
      unfold G μ Parameters.p
      change (a.d:ℝ)/a.n*m i-(a.d:ℝ)/L*m i = (a.d:ℝ)/a.n*m i*(((L:ℝ)-a.n)/L)
      field_simp
    have hMu : a.p*m i ≤ 2*(K i:ℝ) := by
      have hp : (3:ℝ) ≤ P i := hP
      have hl : a.lam/P i < 1 := hLam
      have hLam := (div_lt_one (by linarith only [hp] : 0 < P i)).1 hl
      have hp₂ : (P i)^2 = (K i:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      have hI : a.p*m i-(K i:ℝ) ≤ a.lam+a.lam+a.lam := hi.2.2
      nlinarith only [hp₂,hI,hLam,mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ P i by positivity)]
    rw [he]
    exact ⟨mul_nonneg (by unfold Parameters.p; positivity) (div_nonneg (sub_nonneg.mpr hNL') hL.le),
      mul_le_mul hMu hRatio (div_nonneg (sub_nonneg.mpr hNL') hL.le) (by positivity)⟩
  have hG : Tendsto (fun i => G i/P i) atTop (𝓝 0) := by
    refine squeeze_zero' (hGeom.mono fun _ hi => div_nonneg hi.1 (Real.sqrt_nonneg _)) ?_
      (by simpa only [mul_zero] using hθP.const_mul 2)
    filter_upwards [hGeom,hP.eventually_gt_atTop 0] with i hi hp
    have hp' : 0 < P i := hp
    have he : (P i)^2 = (K i:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    refine (div_le_div_of_nonneg_right hi.2 hp'.le).trans_eq ?_
    rw [← he]
    field_simp
  have hShift : Tendsto (fun i => |μ i-(K i:ℝ)|/P i) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun i => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) ?_
      (by simpa only [mul_zero,add_zero] using (hLam.const_mul 3).add hG)
    filter_upwards [hGeom,location_prefix_mean hs hCase hLoc,hP.eventually_gt_atTop 0] with i hh hi hp
    have hp' : 0 < P i := hp
    have he : μ i-(K i:ℝ) = ((s.params i).p*m i-K i)-G i := by unfold G; ring
    rw [he]
    have hl : (0:ℝ) ≤ (s.params i).p*m i-K i := sub_nonneg.mpr hi.2.1
    refine (div_le_div_of_nonneg_right (abs_sub _ _) hp'.le).trans ?_
    rw [abs_of_nonneg hl,abs_of_nonneg hh.1,add_div,← mul_div_assoc]
    have h : (s.params i).p*m i-K i ≤ (s.params i).lam+(s.params i).lam+(s.params i).lam := hi.2.2
    exact add_le_add (div_le_div_of_nonneg_right (by linarith only [h]) hp'.le) (le_refl _)
  obtain ⟨C,hC,hBand⟩ := location_original_rank_band hs hCase hLoc
  apply Metric.tendsto_nhds.2
  intro e he
  let δ := e/32
  have hδ : 0 < δ := by unfold δ; positivity
  have hCinv : Tendsto (fun i => C/P i) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hP).const_mul C
    change Tendsto (fun i => C*(P i)⁻¹) atTop (𝓝 (C*0)) at h
    simpa only [div_eq_mul_inv,mul_zero] using h
  filter_upwards [hBand δ hδ,location_original_rank_geometry hs hCase hLoc,
    hShift.eventually (gt_mem_nhds (show 0 < δ/2 by positivity)),
    hG.eventually (gt_mem_nhds (show 0 < e*δ/8 by positivity)),
    hCinv.eventually (gt_mem_nhds (show 0 < e/4 by positivity))] with i hBand hGeo hShift hG hCinv
  let a := s.params i
  let L := a.r*a.d
  let F : Test L := fun X => if (prefixCount (m i) X:ℝ) ≤ μ i then 1 else 0
  obtain ⟨hd,hd₂,hm₀,hm,hp,_,_,_,_⟩ := hGeo
  have hn : a.n ≤ L := by exact_mod_cast sub_nonneg.mp (hs.1 i).2.2.1
  have hr : (0:ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
  have hμ : |μ i-(K i:ℝ)| ≤ (δ*P i)/2 := by
    refine ((div_lt_iff₀ hp).1 hShift).le.trans_eq ?_
    ring
  have hdN : a.d ≤ a.n := (Nat.le_add_left _ _).trans (hs.1 i).1.2.2
  have hBound := prefix_count_insertion_bound hdN hn hm.le
    (μ i) (K i:ℝ) (δ*P i) (mul_pos hδ hp) hμ
  have hF : testDistance a.d (insertionTest (halfspaceScore (normalizedNegativePrefix L (m i) a.r)))
      (familyTest (block a (K i))) ≤ testDistance a.d (insertionTest F) (familyTest (block a (K i))) := by
    have hZero : testDistance a.d (halfspaceScore (normalizedNegativePrefix L (m i) a.r)) F = 0 := by
      unfold testDistance expectation
      rw [sum_eq_zero]
      · exact zero_div _
      · intro X hX
        rw [normalized_negative_prefix_test hm₀ (hm.trans_le hn) hr X hX]
        change |(if (prefixCount (m i) X:ℝ) ≤ μ i then (1:ℝ) else 0)-(if (prefixCount (m i) X:ℝ) ≤ μ i then 1 else 0)| = 0
        simp only [abs_zero,sub_self]
    have hDist := insertion_test_distance_le hdN hn
      (halfspaceScore (normalizedNegativePrefix L (m i) a.r)) F
    rw [hZero] at hDist
    simpa only [zero_add] using (test_distance_triangle
      (insertionTest (halfspaceScore (normalizedNegativePrefix L (m i) a.r)))
      (insertionTest F) (familyTest (block a (K i)))).trans
      (add_le_add hDist (le_refl _))
  have hB' (X : Row a.n) (hX : X ∈ slice a.n a.d) :
      familyTest (block a (K i)) X = if (prefixCount (m i) X:ℝ) ≤ (K i:ℝ) then 1 else 0 := by
    have hCast : ((prefixCount (m i) X:ℝ) ≤ (K i:ℝ)) ↔ prefixCount (m i) X ≤ K i := by exact_mod_cast Iff.rfl
    by_cases hc : prefixCount (m i) X ≤ K i
    · have hmem : X ∈ block a (K i) := mem_filter.mpr ⟨hX,hc⟩
      simp only [familyTest,hmem,ite_true,hCast.mpr hc]
    · have hmem : X ∉ block a (K i) := fun h => hc (mem_filter.mp h).2
      simp only [familyTest,hmem,ite_false,not_congr hCast |>.mpr hc]
  have hD : testDistance a.d (insertionTest F) (familyTest (block a (K i))) =
      testDistance a.d (insertionTest (n := a.n) F) (fun X : Row a.n => if (prefixCount (m i) X:ℝ) ≤ (K i:ℝ) then 1 else 0) := by
    unfold testDistance expectation
    congr 1
    exact sum_congr rfl fun X hX => by dsimp only; rw [hB' X hX]
  have hGap : G i/(δ*P i/2) < e/4 := by
    have h := (div_lt_iff₀ hp).1 hG
    apply (div_lt_iff₀ (by positivity : 0 < δ*P i/2)).2
    exact h.trans_eq (by ring)
  change dist (testDistance a.d (insertionTest (halfspaceScore
    (normalizedNegativePrefix L (m i) a.r))) (familyTest (block a (K i)))) 0 < e
  have hNon : 0 ≤ testDistance a.d (insertionTest (halfspaceScore
    (normalizedNegativePrefix L (m i) a.r))) (familyTest (block a (K i))) := by
    unfold testDistance expectation
    exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hNon]
  refine (hF.trans (hD.le.trans hBound)).trans_lt ?_
  change expectation (slice a.n a.d) _+G i/(δ*P i/2) < e
  have heq : 8*δ = e/4 := by unfold δ; ring
  linarith only [hBand,hGap,hCinv,heq,he]

end Window.Location
