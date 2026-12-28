module

public import Joined.Location.AuxiliaryNormal
public import Joined.Location.BenchmarkMeshError
public import Joined.Location.LocationSecondClipScale
public import Joined.Location.LocationSubpower

@[expose] public section

namespace Window.Location

open Filter Finset LastTools
open scoped Topology

/-- The actual block prefix has normal scale bounded below by a fixed
multiple of the square-root rank, with vanishing mean shift. -/
theorem location_original_rank_geometry {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    ∀ᶠ i in atTop, let a := s.params i
      let m := width a (K i)
      let P := (Split.pure a (K i)).P
      let σ := prefixNormalizer a.n a.d m
      let τ := √(1-(a.d:ℝ)/a.n)
      0 < a.d ∧ 2*a.d ≤ a.n ∧ 0 < m ∧ m < a.n ∧
      0 < P ∧ P/2 ≤ σ ∧ P/4 ≤ σ*τ ∧
      (K i:ℝ) ≤ a.p*m ∧ a.p*m-K i ≤ 3*a.lam := by
  filter_upwards [location_prefix_mean hs hCase hLoc,(parameter_growth hs).2.eventually_gt_atTop 0,
    (location_rank_tendsto hs hCase hLoc).eventually_gt_atTop 0] with i hi hd hk
  intro a m P σ τ
  have hV : a.Valid := (hs.1 i).1
  have ht : 1 ≤ a.t := hV.2.1
  have htd : a.t+a.d ≤ a.n := hV.2.2
  have hd' : 0 < a.d := hd
  have hSize : 2*a.d+a.r-3 < a.n-a.t := (hs.1 i).2.2.2.1
  have hWidth : (m:ℝ) ≤ 3*a.n/4 := hi.1
  have hm₀ : 0 < m := (zero_lt_one.trans_le ht).trans_le (Nat.le_add_right _ _)
  have hn₀ : 0 < a.n := by omega
  have hn : (0:ℝ) < a.n := by exact_mod_cast hn₀
  have hn₁ : (0:ℝ) < (a.n:ℝ)-1 := by
    have h : 1 < a.n := by omega
    exact sub_pos.mpr (by exact_mod_cast h)
  have hd₂ : 2*a.d ≤ a.n := by
    have hr := hV.1
    omega
  have hm : m < a.n := by
    have h : (m:ℝ) ≤ 3*a.n/4 := hi.1
    exact_mod_cast (show (m:ℝ) < a.n by linarith only [h,hn])
  have hP : 0 < P := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hP₂ : P^2 = (K i:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hLeft : 1/4 ≤ 1-(m:ℝ)/a.n := by
    have h : (m:ℝ)/a.n ≤ 3/4 := (div_le_iff₀ hn).2 (by linarith only [hWidth])
    linarith only [h]
  have hp : (a.d:ℝ)/a.n ≤ 1/2 := (div_le_iff₀ hn).2 (by
    have h : (2:ℝ)*a.d ≤ a.n := by exact_mod_cast hd₂
    linarith only [h])
  have hτ : 1/2 ≤ τ := (Real.le_sqrt (by norm_num) (by linarith only [hp])).2 (by linarith only [hp])
  have hσ₂ : σ^2 = (a.d:ℝ)*(m*(1-(m:ℝ)/a.n))/((a.n:ℝ)-1) := by
    unfold σ prefixNormalizer
    rw [Real.sq_sqrt (by positivity)]
  have hmMean : a.p*m*(1-(m:ℝ)/a.n) ≤ σ^2 := by
    rw [hσ₂]
    unfold Parameters.p
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hn₁ (by linarith)
  have hMu : (K i:ℝ)/4 ≤ a.p*m*(1-(m:ℝ)/a.n) := by
    have hK : (K i:ℝ) ≤ a.p*m := hi.2.1
    nlinarith only [mul_le_mul hK hLeft (by norm_num : (0:ℝ) ≤ 1/4)
      (hK.trans' (by positivity : (0:ℝ) ≤ K i))]
  have hσ : P/2 ≤ σ := by
    apply (sq_le_sq₀ (by positivity : 0 ≤ P/2) (Real.sqrt_nonneg _)).1
    rw [div_pow,hP₂]
    exact (by norm_num : (K i:ℝ)/2^2 = (K i:ℝ)/4).le.trans (hMu.trans hmMean)
  have hσ' : 0 ≤ σ := Real.sqrt_nonneg _
  have hστ : P/4 ≤ σ*τ := by
    have h := mul_le_mul hσ hτ (by norm_num : (0:ℝ) ≤ 1/2) hσ'
    linarith only [h]
  have hShift : a.p*m-K i ≤ a.lam+a.lam+a.lam := hi.2.2
  exact ⟨hd,hd₂,hm₀,hm,hP,hσ,hστ,hi.2.1,by linarith only [hShift]⟩

/-- The cutoff band with width δ square-root ranks has mass at most
a constant times δ plus a vanishing inverse-rank term. -/
theorem location_original_rank_band {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ > 0, ∀ᶠ i in atTop, let a := s.params i
      let m := width a (K i)
      let P := (Split.pure a (K i)).P
      expectation (slice a.n a.d) (fun X => if (K i:ℝ)-δ*P < (prefixCount m X:ℝ) ∧
        (prefixCount m X:ℝ) ≤ (K i:ℝ)+δ*P then 1 else 0) ≤ 8*δ+C/P := by
  classical
  obtain ⟨C,hC,hCLT⟩ := prefix_count_normal WindowCompare.permutation_bound
  refine ⟨4*C,by positivity,?_⟩
  intro δ hδ
  filter_upwards [location_original_rank_geometry hs hCase hLoc] with i hi
  intro a m P
  let S := slice a.n a.d
  let σ := prefixNormalizer a.n a.d m
  let τ := √(1-(a.d:ℝ)/a.n)
  let μ := (a.d:ℝ)*(m/(a.n:ℝ))
  let A := (K i:ℝ)-δ*P
  let B := (K i:ℝ)+δ*P
  obtain ⟨hd,hd₂,hm₀,hm,hP,hσ,hστ,_,_⟩ := hi
  have hDen : 0 < σ*τ := by linarith only [hP,hστ]
  have hAB : A ≤ B := by unfold A B; nlinarith only [mul_nonneg hδ.le hP.le]
  have hUp := hCLT a.n a.d m hd hd₂ hm₀ hm B
  have hLo := hCLT a.n a.d m hd hd₂ hm₀ hm A
  have hBand : expectation S (fun X => if A < (prefixCount m X:ℝ) ∧ (prefixCount m X:ℝ) ≤ B then 1 else 0) =
      density S (fun X => (prefixCount m X:ℝ) ≤ B)-density S (fun X => (prefixCount m X:ℝ) ≤ A) := by
    have hPart : ∀ y : ℝ, density S (fun X => (prefixCount m X:ℝ) ≤ y) =
        expectation S (fun X => if (prefixCount m X:ℝ) ≤ y then 1 else 0) := by
      intro y
      unfold density expectation
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [hPart,hPart]
    unfold expectation
    rw [← sub_div,← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro X _
    by_cases hA : (prefixCount m X:ℝ) ≤ A
    · have hB := hA.trans hAB
      simp [hA,hB,not_lt.mpr hA]
    · by_cases hB : (prefixCount m X:ℝ) ≤ B <;> simp [hA,hB,lt_of_not_ge hA]
  change expectation S _ ≤ _
  rw [hBand]
  have hQ := normal_cdf_increment (div_le_div_of_nonneg_right (sub_le_sub_right hAB μ) hDen.le)
  have hWindow : (B-μ)/(σ*τ)-(A-μ)/(σ*τ) ≤ 8*δ := by
    rw [← sub_div,sub_sub_sub_cancel_right]
    apply (div_le_iff₀ hDen).2
    have h := mul_le_mul_of_nonneg_left hστ (show 0 ≤ 8*δ by positivity)
    unfold A B
    linarith only [h]
  have hU := (le_abs_self _).trans hUp
  have hL := (neg_le_abs _).trans hLo
  have hσp : 0 < σ := by linarith only [hσ,hP]
  have hE := div_le_div_of_nonneg_left hC.le (show 0 < P/2 by positivity) hσ
  change _ ≤ 8*δ+4*C/P
  nlinarith only [hU,hL,hQ,hWindow,hE,show C/(P/2)+C/(P/2) = 4*C/P by ring]

end Window.Location

namespace Window.Location

open Filter Finset LastTools
open scoped Topology

/-- The fixed block cutoff has limiting density one half. -/
theorem location_block_density_limit {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    Tendsto (fun i => ((block (s.params i) (K i)).card:ℝ)/(slice (s.params i).n (s.params i).d).card)
      atTop (𝓝 (1/2)) := by
  obtain ⟨C,hC,hN⟩ := prefix_count_normal WindowCompare.permutation_bound
  let P i := (Split.pure (s.params i) (K i)).P
  have hP : Tendsto P atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (location_rank_tendsto hs hCase hLoc))
  have hE := ((tendsto_inv_atTop_zero.comp hP).const_mul (2*C)).add
    ((location_lambda_div_root_rank hs hCase hLoc).const_mul 12)
  rw [mul_zero,mul_zero,add_zero] at hE
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [location_original_rank_geometry hs hCase hLoc,hE.eventually (gt_mem_nhds hε)] with i hi he
  let a := s.params i
  let m := width a (K i)
  let σ := prefixNormalizer a.n a.d m
  let τ := √(1-(a.d:ℝ)/a.n)
  let μ := a.p*m
  obtain ⟨hd,hd₂,hm₀,hm,hp,hσ,hστ,hμ₀,hμ₁⟩ := hi
  have hDen : 0 < σ*τ := by linarith only [hp,hστ]
  have hσ' : 0 < σ := by linarith only [hp,hσ]
  have h := hN a.n a.d m hd hd₂ hm₀ hm (K i)
  have hCast (X : Row a.n) : ((prefixCount m X:ℝ) ≤ (K i:ℝ)) ↔ prefixCount m X ≤ K i := by
    exact_mod_cast (Iff.rfl : prefixCount m X ≤ K i ↔ prefixCount m X ≤ K i)
  rw [show (a.d:ℝ)*(m/(a.n:ℝ)) = μ by unfold μ Parameters.p; ring] at h
  simp only [hCast] at h
  let z := ((K i:ℝ)-μ)/(σ*τ)
  have hz : z ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hμ₀) hDen.le
  have hzero : normalCDF 0 = 1/2 := (LastTools.Phi_eq_gaussian 0).symm.trans LastTools.Phi_zero
  have hCDF : |normalCDF z-1/2| ≤ 12*a.lam/P i := by
    rw [← hzero,abs_of_nonpos (sub_nonpos.mpr (normal_cdf_mono hz))]
    refine (show -(normalCDF z-normalCDF 0) ≤ -z by linarith only [normal_cdf_increment hz]).trans ?_
    change -(((K i:ℝ)-μ)/(σ*τ)) ≤ _
    rw [← neg_div,neg_sub]
    have hp₀ : 0 ≤ 3*a.lam := mul_nonneg (by norm_num)
      ((by norm_num : (0:ℝ) ≤ 1/100).trans (Sequence.lambda_lower hs i))
    exact (div_le_div_of_nonneg_right hμ₁ hDen.le).trans
      ((div_le_div_of_nonneg_left hp₀ (by positivity : 0 < P i/4) hστ).trans_eq (by ring))
  rw [Real.dist_eq]
  refine ((abs_sub_le _ (normalCDF z) _).trans (add_le_add h hCDF)).trans_lt ?_
  have hp' : 0 < P i/2 := by positivity
  have hC' := (div_le_div_of_nonneg_left hC.le hp' hσ).trans_eq
    (show C/(P i/2) = (2*C)*(P i)⁻¹ by ring)
  have he' : (2*C)*(P i)⁻¹+12*(a.lam/P i) < ε := he
  linarith only [hC',he',show 12*a.lam/P i = 12*(a.lam/P i) by ring]

end Window.Location
