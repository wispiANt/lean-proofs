module

public import Joined.Location.LocationLikelihood
public import Joined.Location.PrecisionActualMoment
public import Joined.Location.PrecisionJointLimits

@[expose] public section

namespace Window.Location

open Filter Finset LastTools
open scoped Topology

noncomputable def precisionHomogeneousFactor (a : Parameters) : ℝ :=
  √((((a.r*a.d-1:ℕ):ℝ))/((a.r*a.d:ℕ):ℝ))

theorem precision_homogeneous_factor_bounds (a : Parameters) (h : 2 ≤ a.r*a.d) :
    1/2 ≤ precisionHomogeneousFactor a ∧ precisionHomogeneousFactor a ≤ 1 := by
  let L := a.r*a.d
  have hp : (0:ℝ) < L := by exact_mod_cast (show 0 < L from (by norm_num : 0 < 2).trans_le h)
  have hl : (2:ℝ) ≤ L := by exact_mod_cast h
  have he : ((L-1:ℕ):ℝ) = (L:ℝ)-1 := by rw [Nat.cast_sub (show 1 ≤ L from (by norm_num : 1 ≤ 2).trans h),Nat.cast_one]
  unfold precisionHomogeneousFactor
  change 1/2 ≤ √(((L-1:ℕ):ℝ)/L) ∧ √(((L-1:ℕ):ℝ)/L) ≤ 1
  rw [he]
  constructor
  · apply (Real.le_sqrt (by norm_num) (div_nonneg (by linarith only [hl]) hp.le)).2
    exact (le_div_iff₀ hp).2 (by nlinarith only [hl])
  · exact (Real.sqrt_le_sqrt (div_le_one_of_le₀ (by linarith only [hl]) hp.le)).trans_eq Real.sqrt_one

theorem precision_homogeneous_score_eq {s : Sequence} (hs : s.Base) (ε : ℝ)
    (v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ) (i : ℕ) (X : Row ((s.params i).r*(s.params i).d)) :
    (locationClipped hs ε v).V i X = precisionHomogeneousFactor (s.params i)*score (v i) X := by
  unfold HomogeneousSequence.V score
  rw [mul_sum]
  rfl

theorem precision_rank_mesh_rate {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    Tendsto (fun i => (s.params i).lam/(K i:ℝ)) atTop (𝓝 0) := by
  let P i := (Split.pure (s.params i) (K i)).P
  have hP : Tendsto P atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (location_rank_tendsto hs hCase hLoc))
  have h := (location_lambda_div_root_rank hs hCase hLoc).mul (tendsto_inv_atTop_zero.comp hP)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [hP.eventually_gt_atTop 0] with i hp
  have he : (P i)^2 = (K i:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  change (s.params i).lam/P i*(P i)⁻¹ = _
  rw [← he]
  ring

theorem precision_fixed_rank_data {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      let a := s.params i
      let h := locationEndSteps a ε
      let b := Split.pure a (K i)
      let b' := Split.pure (auxiliaryParameters a h) (K i)
      let η₁ := ((b.m-b'.m:ℕ):ℝ)/b'.m
      let η₂ := ((b'.N-b.N:ℕ):ℝ)/b.N
      b.m ≤ a.n ∧ b'.m ≤ a.r*a.d ∧ 0 < b'.m ∧ 0 < b.N ∧ b'.m ≤ b.m ∧ b.N ≤ b'.N ∧
      η₁+η₂ ≤ C*a.lam/(K i:ℝ) ∧ η₁ ≤ 1/48 ∧ η₂ ≤ 1/48 ∧
      (((a.t-h:ℕ):ℝ)/a.r) ≤ 2 ∧
      ∀ j ∈ rankBand (locationBandRadius (K i)),
        let k := precisionFirstRank (K i) j
        let l := precisionLastRank b.g j
        0 < k ∧ k < b'.m ∧ 0 < l ∧ l < b.N ∧ k+l = a.d ∧
        (k:ℤ) = (K i:ℤ)+j ∧ (k:ℝ)/b'.m ≤ 4/(a.r:ℝ) ∧ (l:ℝ)/b'.N ≤ 4/(a.r:ℝ) := by
  let h i := locationEndSteps (s.params i) ε
  have hH : ∀ᶠ i in atTop, h i ≤ (s.params i).t ∧
      (((s.params i).t-h i:ℕ):ℝ)/(s.params i).r ≤ 2 :=
    (location_end_step_properties hs hCase ε hε hε₁).mono fun _ hi => ⟨hi.1,hi.2.trans (by linarith only [hε₁])⟩
  obtain ⟨C,hC,hGeo⟩ := location_precision_band_geometry hs hCase hLoc hH
  have hRate := (precision_rank_mesh_rate hs hCase hLoc).const_mul C
  rw [mul_zero] at hRate
  refine ⟨C,hC,?_⟩
  filter_upwards [hGeo,hRate.eventually_lt_const (by norm_num : (0:ℝ) < 1/48),hH,hLoc.1] with i hg hsml hh hp
  intro a h₁ b b' η₁ η₂
  have hsum : η₁+η₂ ≤ 1/48 := hg.2.2.2.2.1.trans (by
    have ht := hsml.le
    rwa [mul_div_assoc] )
  have hn : a.n ≤ a.r*a.d := by exact_mod_cast sub_nonneg.mp (hs.1 i).2.2.1
  refine ⟨hp.2.le,hg.1.trans (hp.2.le.trans hn),hg.2.2.1,hg.2.2.2.1,hg.1,hg.2.1,
    hg.2.2.2.2.1,(le_add_of_nonneg_right (by unfold η₂; positivity)).trans hsum,
    (le_add_of_nonneg_left (by unfold η₁; positivity)).trans hsum,hh.2,?_⟩
  intro j hj k l
  have hj' : |j| ≤ locationBandRadius (K i) := abs_le.mpr (mem_Icc.mp hj)
  obtain ⟨k₁,l₁,hk,hl,hkl,hk₀,hkm,hl₀,hlN,hkr,hlr⟩ := hg.2.2.2.2.2 j hj'
  have heK : k = k₁ := by unfold k precisionFirstRank; omega
  have hl' : (l₁:ℤ) = (b.g:ℤ)-j := hl
  have heL : l = l₁ := by unfold l precisionLastRank; omega
  exact ⟨heK ▸ hk₀,heK ▸ hkm,heL ▸ hl₀,heL ▸ hlN,by rw [heK,heL]; exact hkl,
    heK ▸ hk,heK ▸ hkr,heL ▸ hlr⟩

set_option maxHeartbeats 1300000 in
theorem precision_original_band_reweight {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000) :
    ∀ᶠ i in atTop, let a := s.params i
      let b := Split.pure a (K i)
      let b' := Split.pure (auxiliaryParameters a (locationEndSteps a ε)) (K i)
      ∀ j ∈ rankBand (locationBandRadius (K i)),b.W j ≤ 2*b'.W j := by
  let h i := locationEndSteps (s.params i) ε
  let P i := (Split.pure (s.params i) (K i)).P
  let Λ i := (s.params i).lam
  let R i := locationBandRadius (K i)
  have hP : Tendsto P atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (location_rank_tendsto hs hCase hLoc))
  have hH : ∀ᶠ i in atTop, h i ≤ (s.params i).t ∧
      (((s.params i).t-h i:ℕ):ℝ)/(s.params i).r ≤ 2 :=
    (location_end_step_properties hs hCase ε hε hε₁).mono fun _ hi => ⟨hi.1,hi.2.trans (by linarith only [hε₁])⟩
  obtain ⟨C,hC,h⟩ := location_central_likelihood hs hCase hLoc 2 (by norm_num) hH
  have hLam := location_lambda_div_root_rank hs hCase hLoc
  have hSq : Tendsto (fun i => (Λ i)^2/(K i:ℝ)) atTop (𝓝 0) := by
    have hh := hLam.pow 2
    change Tendsto (fun i => (Λ i/√(K i:ℝ))^2) atTop (𝓝 ((0:ℝ)^2)) at hh
    simpa only [P,Split.P,div_pow,zero_pow (by decide : (2:ℕ) ≠ 0),
      Real.sq_sqrt (Nat.cast_nonneg _)] using hh
  have hL := ((hSq.add (location_band_scale hs hCase hLoc).2).const_mul C)
  rw [add_zero,mul_zero] at hL
  obtain ⟨_,_,_,_,hComp⟩ := location_rank_comparison hs hCase hLoc
  have hRanks := central_likelihood_ranks hs hCase hLoc (hH.mono fun _ hi => hi.1)
  filter_upwards [h,hL.eventually_lt_const one_pos,hP.eventually_ge_atTop 1,hRanks,hComp,
    (location_band_scale hs hCase hLoc).1] with i hR hSm hP hRanks hComp hBand
  intro a b b' j hj
  have hj' : |(j:ℝ)| ≤ R i := by exact_mod_cast abs_le.mpr (mem_Icc.mp hj)
  have hP' : (1:ℝ) ≤ P i := hP
  have hw : 0 ≤ P i*Real.log (P i) := mul_nonneg (zero_le_one.trans hP') (Real.log_nonneg hP')
  have hFloor : (R i:ℝ) ≤ P i*Real.log (P i) := Nat.floor_le hw
  have hK : (0:ℝ) ≤ K i := Nat.cast_nonneg _
  have hΛ : 0 ≤ Λ i := (by norm_num : (0:ℝ) ≤ 1/100).trans (Sequence.lambda_lower hs i)
  have hE := hR j (hj'.trans hFloor)
  have hSm' : C*(Λ i)^2/(K i:ℝ)+C*Λ i*(R i:ℝ)/(K i:ℝ) ≤ 1 := by
    have h := hSm.le
    change C*((Λ i)^2/(K i:ℝ)+Λ i/(K i:ℝ)*(R i:ℝ)) ≤ 1 at h
    convert h using 1 <;> ring
  have hE' : |b.W j/b'.W j-1| ≤ 1 := by
    refine hE.trans ?_
    change C*Λ i*(Λ i+|(j:ℝ)|)/(K i:ℝ) ≤ 1
    have hh := mul_le_mul_of_nonneg_left (add_le_add_right hj' (Λ i)) (mul_nonneg hC.le hΛ)
    refine (div_le_div_of_nonneg_right hh hK).trans ?_
    convert hSm' using 1 <;> ring
  have hGin : (K i:ℝ)/3 ≤ b.g := hComp.2.2.1
  have hjin : |(j:ℝ)| ≤ min ((K i:ℝ)/4) ((b.g:ℝ)/4) :=
    hj'.trans (hBand.2.trans (le_min (by linarith only [hK]) (by linarith only [hGin])))
  have hr : (b'.rank j).Nonempty := (hRanks j hjin).2
  have hW : 0 < b'.W j := by
    have hn : (slice (a.r*a.d) a.d).Nonempty := by
      rcases hr with ⟨X,hX⟩
      exact ⟨X,(show X ∈ slice (a.r*a.d) a.d ∧ b'.offset X = j from mem_filter.mp hX).1⟩
    exact div_pos (by exact_mod_cast hr.card_pos) (by exact_mod_cast hn.card_pos)
  have ht : b.W j/b'.W j ≤ 2 := by linarith only [(abs_le.mp hE').2]
  exact (div_le_iff₀ hW).mp ht

end Window.Location
