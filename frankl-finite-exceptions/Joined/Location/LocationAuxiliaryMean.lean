module

public import Joined.Location.AuxiliaryMean
public import Joined.Location.LocationAuxiliaryKernel
public import Joined.Location.LocationLikelihood
public import Joined.Location.RankWeightedDisagreement

@[expose] public section

namespace Window.Location

open Finset Filter LastTools Asymptotics
open scoped Topology

noncomputable def precisionRankCut (j : ℤ) : ℝ := if j ≤ 0 then 1 else 0

noncomputable def locationAuxiliaryRankError (s : Sequence) (ε : ℝ) (K i : ℕ) : ℝ :=
  let a := s.params i
  let b := Split.pure (auxiliaryParameters a (locationEndSteps a ε)) K
  let g := locationAuxiliaryTest s ε K i
  ∑ j ∈ rankBand (locationBandRadius K), b.W j*|(j:ℝ)| * |rankTestMean b g j-precisionRankCut j|

/-- A bound on the first rank moment of the auxiliary error gives the
lower mean required for either application of H. -/
theorem location_auxiliary_mean_rate {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i))) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K)
    (V : ℕ → ℝ) (C₀ : ℝ) (hC₀ : 0 < C₀)
    (hV : ∀ᶠ i in atTop, 0 ≤ V i ∧ locationAuxiliaryRankError s ε (K i) i ≤
      C₀*(Split.pure (s.params i) (K i)).P*V i) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, let a := s.params i
      let P := (Split.pure a (K i)).P
      1/2-C*((1+a.lam*V i)/P) ≤
        expectation (slice (a.r*a.d) a.d) (locationAuxiliaryTest s ε (K i) i) := by
  classical
  let h i := locationEndSteps (s.params i) ε
  let P i := (Split.pure (s.params i) (K i)).P
  let E i := 2*Real.exp (-(1/32:ℝ)*(Real.log (P i))^2)
  have hH : ∀ᶠ i in atTop, h i ≤ (s.params i).t ∧
      (((s.params i).t-h i:ℕ):ℝ)/(s.params i).r ≤ 2 := by
    filter_upwards [location_end_step_properties hs hCase ε hε hε₁] with i hi
    exact ⟨hi.1,hi.2.trans (by linarith only [hε₁])⟩
  obtain ⟨D,hD,hLik⟩ := location_central_likelihood hs hCase hLoc 2 (by norm_num) hH
  obtain ⟨B,hB,hNorm⟩ := auxiliary_rank_cdf_bound hs hCase hLoc 2 (by norm_num) hH
  have hP : Tendsto P atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (location_rank_tendsto hs hCase hLoc))
  have hTail := location_rank_tail_bounds hs hCase hLoc (hH.mono fun _ hi => hi.1)
  have hE : IsLittleO atTop E (fun i => (P i)⁻¹) := by
    simpa only [E,Real.rpow_neg_one] using (log_square_tail_littleO P hP (1/32) 1 (by norm_num)).const_mul_left 2
  have hLam := location_lambda_power_div_rank_power hs hCase hLoc 2 1 (by norm_num) one_pos
  simp only [Real.rpow_two,Real.rpow_one] at hLam
  obtain ⟨_,_,_,_,hComp⟩ := location_rank_comparison hs hCase hLoc
  refine ⟨B+D+3+D*C₀,by positivity,?_⟩
  filter_upwards [hV,hLik,hNorm,hTail,hE.bound one_pos,hP.eventually_ge_atTop 1,
    hLam.eventually_lt_const one_pos,hLoc.1,(location_band_scale hs hCase hLoc).1,hComp,
    central_likelihood_ranks hs hCase hLoc (hH.mono fun _ hi => hi.1),location_auxiliary_kernel_properties hs hCase hf ε hε hε₁ hLoc] with
    i hV hLik hNorm hTail hE hP hLam hLoc hBand hComp hRank hG
  let a := s.params i
  let a' := auxiliaryParameters a (h i)
  let b := Split.pure a (K i)
  let b' := Split.pure a' (K i)
  let C := rankBand (locationBandRadius (K i))
  let S := rankSupport b ∪ rankSupport b' ∪ C
  let g := locationAuxiliaryTest s ε (K i) i
  let f := familyTest (s.family i)
  have hp : 0 < P i := zero_lt_one.trans_le hP
  have hPk : (P i)^2 = (K i:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hK : (0:ℝ) < K i := hPk ▸ sq_pos_of_pos hp
  have ha : 0 ≤ a.lam := (by norm_num : (0:ℝ) ≤ 1/100).trans (Sequence.lambda_lower hs i)
  have hQ : 0 ≤ P i*Real.log (P i) := mul_nonneg hp.le (Real.log_nonneg hP)
  have hSC : C ⊆ S := subset_union_right
  have hS (X : Row a.n) (hX : X ∈ slice a.n a.d) : b.offset X ∈ S :=
    mem_union_left _ (mem_union_left _ (rank_offset_mem_support b X hX))
  have hS' (X : Row a'.n) (hX : X ∈ slice a'.n a'.d) : b'.offset X ∈ S :=
    mem_union_left _ (mem_union_right _ (rank_offset_mem_support b' X hX))
  have hd : a.d ≤ a.n := (Nat.le_add_left _ _).trans (hs.1 i).1.2.2
  have hn : a.n ≤ a'.n := by exact_mod_cast sub_nonneg.mp (hs.1 i).2.2.1
  have hdom : 0 ≤ ∑ j ∈ S,b.W j*(rankTestMean b f j-precisionRankCut j) :=
    block_dominance_rank_mean (K i) (s.family i) (hs.1 i).2.2.2.2.2.2 hLoc.2.le
      (hs.1 i).2.2.2.2.2.1.1 S hS
  have hmatch (j : ℤ) (hj : j ∈ C) : rankTestMean b f j = rankTestMean b' g j := by
    have hj' : |j| ≤ locationBandRadius (K i) := by
      apply abs_le.mpr
      exact mem_Icc.mp hj
    exact hG.2.2 j hj'
  let A := D*a.lam^2/(K i:ℝ)
  let D' := D*a.lam/(K i:ℝ)
  have hRatio (j : ℤ) (hj : j ∈ C) : |b.W j-b'.W j| ≤ b'.W j*(A+D'*|(j:ℝ)|) := by
    have he := (rank_cast_abs_floor hQ j).1 hj
    have h := hLik j he
    have hjInt : |j| ≤ locationBandRadius (K i) := abs_le.mpr (mem_Icc.mp hj)
    have hjReal : |(j:ℝ)| ≤ (locationBandRadius (K i):ℝ) := by exact_mod_cast hjInt
    have hSmall : (K i:ℝ)/3 ≤ b.g := hComp.2.2.1
    have hBounds : |(j:ℝ)| ≤ min ((K i:ℝ)/4) ((b.g:ℝ)/4) :=
      hjReal.trans (hBand.2.trans (le_min (by linarith only [hK]) (by linarith only [hSmall])))
    have hjRank := (hRank j hBounds).2
    have hw : 0 < b'.W j := by
      unfold Split.W
      apply div_pos
      · exact_mod_cast hjRank.card_pos
      · rw [slice,card_powersetCard,card_univ,Fintype.card_fin]
        exact_mod_cast Nat.choose_pos (hd.trans hn)
    change |b.W j/b'.W j-1| ≤ _ at h
    rw [show b.W j/b'.W j-1 = (b.W j-b'.W j)/b'.W j from
      by rw [sub_div,div_self hw.ne'],abs_div,abs_of_pos hw,div_le_iff₀ hw] at h
    exact h.trans_eq (by unfold A D'; ring)
  have hM := auxiliary_mean_from_rank_discrepancy b b' f g S C hSC hS' (hd.trans hn)
    (hf.1 i).1 hG.2.1 hmatch precisionRankCut (fun j => by unfold precisionRankCut; split <;> simp)
    hdom A D' (by unfold A; positivity) hRatio
  have hTailEq : S \ C = S.filter (fun j : ℤ => P i*Real.log (P i) < |(j:ℝ)|) := by
    ext j
    have hMem : j ∈ C ↔ |(j:ℝ)| ≤ P i*Real.log (P i) := rank_cast_abs_floor hQ j
    constructor
    · intro hj
      obtain ⟨hS,hC⟩ := mem_sdiff.mp hj
      exact mem_filter.mpr ⟨hS,lt_of_not_ge (fun h => hC (hMem.mpr h))⟩
    · intro hj
      obtain ⟨hS,hj⟩ := mem_filter.mp hj
      exact mem_sdiff.mpr ⟨hS,fun h => (not_le_of_gt hj) (hMem.mp h)⟩
  have hTail₁ : ∑ j ∈ S \ C,b.W j ≤ E i := by
    rw [hTailEq,rank_weight_tail b S hS]
    exact hTail.1
  have hTail₂ : ∑ j ∈ S \ C,b'.W j ≤ E i := by
    rw [hTailEq,rank_weight_tail b' S hS']
    exact hTail.2
  have hI : ∑ j ∈ S,b'.W j*precisionRankCut j =
      density (slice a'.n a'.d) (fun X => prefixCount b'.m X ≤ K i) := by
    rw [rank_weighted_sum b' S hS']
    unfold precisionRankCut density expectation
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have he (X : Row a'.n) : b'.offset X ≤ 0 ↔ prefixCount b'.m X ≤ K i := by
      change (_:ℤ)-(K i:ℤ) ≤ 0 ↔ _
      omega
    have hF : (slice a'.n a'.d).filter (fun X => b'.offset X ≤ 0) =
        (slice a'.n a'.d).filter (fun X => prefixCount b'.m X ≤ K i) := by
      ext X
      simp only [mem_filter,he]
    rw [hF]
  rw [hI] at hM
  have hI' := (abs_le.mp hNorm).1
  change -(B/P i) ≤ density (slice a'.n a'.d) (fun X => prefixCount b'.m X ≤ K i)-1/2 at hI'
  have hTiny : E i ≤ 1/P i := by
    change ‖E i‖ ≤ 1*‖(P i)⁻¹‖ at hE
    simpa only [Real.norm_eq_abs,one_mul,abs_of_nonneg (show 0 ≤ E i by unfold E; positivity),
      abs_of_pos (inv_pos.mpr hp),one_div] using hE
  have hVM : (∑ j ∈ C,b'.W j*|(j:ℝ)| * |rankTestMean b' g j-precisionRankCut j|) ≤ C₀*P i*V i := hV.2
  have hR := mul_le_mul_of_nonneg_left hVM (show 0 ≤ D' by unfold D'; positivity)
  change _ ≤ D'*(C₀*P i*V i) at hR
  have hKey : D'*(C₀*P i*V i) = D*C₀*(a.lam*V i/P i) := by
    unfold D'
    rw [← hPk]
    field_simp
  rw [hKey] at hR
  have hl : a.lam^2/P i ≤ 1 := (show a.lam^2/P i < 1 from hLam).le
  have hA : A ≤ D/P i := by
    unfold A
    rw [← hPk]
    apply (le_of_mul_le_mul_right _ hp)
    field_simp
    nlinarith only [(div_le_iff₀ hp).1 hl,mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).1 hl) hD.le]
  have hVP : 0 ≤ a.lam*V i/P i := div_nonneg (mul_nonneg ha hV.1) hp.le
  have hExtra1 : 0 ≤ D*C₀/P i := by positivity
  have hExtra2 : 0 ≤ (B+D+3)*(a.lam*V i/P i) := mul_nonneg (by positivity) hVP
  have hSum : B/P i+D/P i+3*(1/P i)+D*C₀*(a.lam*V i/P i) ≤
      (B+D+3+D*C₀)*((1+a.lam*V i)/P i) := by
    rw [show (B+D+3+D*C₀)*((1+a.lam*V i)/P i) =
      B/P i+D/P i+3*(1/P i)+D*C₀*(a.lam*V i/P i)+(D*C₀/P i+(B+D+3)*(a.lam*V i/P i)) by ring]
    exact le_add_of_nonneg_right (add_nonneg hExtra1 hExtra2)
  change 1/2-(B+D+3+D*C₀)*((1+a.lam*V i)/P i) ≤ expectation (slice a'.n a'.d) g
  have hCost := add_le_add (add_le_add (add_le_add hA hR) hTail₁)
    (mul_le_mul_of_nonneg_left hTail₂ (show (0:ℝ) ≤ 2 by norm_num))
  have hCost' : _ ≤ D/P i+D*C₀*(a.lam*V i/P i)+3*(1/P i) := hCost.trans (by
    have h := (mul_le_mul_of_nonneg_left hTiny (show (0:ℝ) ≤ 3 by norm_num))
    linarith only [h])
  have hFull : 1/2-(B/P i+D/P i+3*(1/P i)+D*C₀*(a.lam*V i/P i)) ≤
      expectation (slice a'.n a'.d) g := by
    change density (slice a'.n a'.d) (fun X => prefixCount b'.m X ≤ K i)-
      (A+D'*(∑ j ∈ C,b'.W j*|(j:ℝ)| * |rankTestMean b' g j-precisionRankCut j|)+
        (∑ j ∈ S \ C,b.W j)+2*(∑ j ∈ S \ C,b'.W j)) ≤ expectation (slice a'.n a'.d) g at hM
    linarith only [hM,hI',hCost']
  exact (sub_le_sub_left hSum _).trans hFull

end Window.Location

namespace Window.Location

open Finset Filter LastTools Asymptotics
open scoped Topology

private theorem abs_rank_first_moment_le {S : Finset ℤ} (w : ℤ → ℝ)
    (hw : ∀ j ∈ S, 0 ≤ w j) (hMass : ∑ j ∈ S,w j ≤ 1) :
    ∑ j ∈ S,w j*|(j:ℝ)| ≤ √(∑ j ∈ S,w j*(j:ℝ)^2) := by
  let a j := √(w j)
  let b j := √(w j)*|(j:ℝ)|
  have hA : (∑ j ∈ S,(a j)^2) = ∑ j ∈ S,w j :=
    sum_congr rfl fun j hj => Real.sq_sqrt (hw j hj)
  have hB : (∑ j ∈ S,(b j)^2) = ∑ j ∈ S,w j*(j:ℝ)^2 := by
    apply sum_congr rfl
    intro j hj
    simp only [b,mul_pow,Real.sq_sqrt (hw j hj),sq_abs]
  have hPair : (∑ j ∈ S,a j*b j) = ∑ j ∈ S,w j*|(j:ℝ)| := by
    apply sum_congr rfl
    intro j hj
    rw [show a j*b j = (√(w j))^2*|(j:ℝ)| by unfold a b; ring,
      Real.sq_sqrt (hw j hj)]
  have h := sum_mul_sq_le_sq_mul_sq S a b
  rw [hA,hB,hPair] at h
  have hS := sum_nonneg fun j hj => mul_nonneg (hw j hj) (sq_nonneg (j:ℝ))
  refine (sq_le_sq₀ (sum_nonneg fun j hj => mul_nonneg (hw j hj) (abs_nonneg _))
    (Real.sqrt_nonneg _)).1 ?_
  rw [Real.sq_sqrt hS]
  exact h.trans (mul_le_of_le_one_left hS hMass)

/-- Before using alignment, the central rank first moment already
gives the coarse auxiliary mean lower bound on the scale lambda/P. -/
theorem location_auxiliary_coarse_mean {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i)))
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000) {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, let a := s.params i; let P := (Split.pure a (K i)).P
      1/2-C*(a.lam/P) ≤
        expectation (slice (a.r*a.d) a.d) (locationAuxiliaryTest s ε (K i) i) := by
  let h i := locationEndSteps (s.params i) ε
  have hh : ∀ᶠ i in atTop, h i ≤ (s.params i).t ∧
      (((s.params i).t-h i:ℕ):ℝ)/(s.params i).r ≤ 2 := by
    filter_upwards [location_end_step_properties hs hCase ε hε hε₁] with i hi
    exact ⟨hi.1,hi.2.trans (by linarith only [hε₁])⟩
  have hV : ∀ᶠ i in atTop, 0 ≤ (fun _ : ℕ => (1:ℝ)) i ∧
      locationAuxiliaryRankError s ε (K i) i ≤ 4*(Split.pure (s.params i) (K i)).P*(fun _ : ℕ => (1:ℝ)) i := by
    filter_upwards [location_central_rank_data hs hCase hLoc 2 (by norm_num) hh,
      location_auxiliary_kernel_properties hs hCase hf ε hε hε₁ hLoc] with i hi hG
    let a := s.params i
    let a' := auxiliaryParameters a (h i)
    let b' := Split.pure a' (K i)
    let S := rankBand (locationBandRadius (K i))
    let g := locationAuxiliaryTest s ε (K i) i
    have hd : a'.d ≤ a'.n := by
      have hn : a.n ≤ a'.n := by exact_mod_cast sub_nonneg.mp (hs.1 i).2.2.1
      exact ((Nat.le_add_left _ _).trans (hs.1 i).1.2.2).trans hn
    have hS : ∀ X ∈ slice a'.n a'.d, b'.offset X ∈ rankSupport b' ∪ S :=
      fun X hX => mem_union_left _ (rank_offset_mem_support b' X hX)
    have hMass : ∑ j ∈ S,b'.W j ≤ 1 := by
      rw [← rank_weight_sum b' (rankSupport b' ∪ S) hS hd]
      exact sum_le_sum_of_subset_of_nonneg (subset_union_right) (fun _ _ _ => by unfold Split.W; positivity)
    have hW j : 0 ≤ b'.W j := by unfold Split.W; positivity
    have hErr (j : ℤ) : |rankTestMean b' g j-precisionRankCut j| ≤ 1 := by
      have h := rank_test_mean_range b' g j hG.2.1
      unfold precisionRankCut
      split
      · exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
      · exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    have hMom : (∑ j ∈ S,b'.W j*(j:ℝ)^2) ≤ 10*(K i:ℝ) := by
      convert hi.2.2.2 using 1 <;> norm_num
    refine ⟨zero_le_one,?_⟩
    change ∑ j ∈ S,b'.W j*|(j:ℝ)| * |rankTestMean b' g j-precisionRankCut j| ≤ 4*(Split.pure a (K i)).P*1
    rw [mul_one]
    refine (sum_le_sum fun j _ => mul_le_of_le_one_right
      (mul_nonneg (hW j) (abs_nonneg _)) (hErr j)).trans
      ((abs_rank_first_moment_le b'.W (fun j _ => hW j) hMass).trans ?_)
    have h := Real.sqrt_le_sqrt hMom
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 10)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by norm_num : (10:ℝ) ≤ 16) |>.trans_eq
      (show √(16:ℝ) = 4 by norm_num)) (Real.sqrt_nonneg _))
  obtain ⟨C,hC,hM⟩ := location_auxiliary_mean_rate hs hCase hf ε hε hε₁ hLoc
    (fun _ => 1) 4 (by norm_num) hV
  refine ⟨101*C,by positivity,?_⟩
  filter_upwards [hM,(location_rank_tendsto hs hCase hLoc).eventually_gt_atTop 0] with i hi hk
  let a := s.params i
  let P := (Split.pure a (K i)).P
  have hp : 0 < P := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hLam : (1/100:ℝ) ≤ a.lam := Sequence.lambda_lower hs i
  have h : (1+a.lam*1)/P ≤ 101*(a.lam/P) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hLam]) hp.le
  change 1/2-101*C*(a.lam/P) ≤ _
  have hRate := mul_le_mul_of_nonneg_left h hC.le
  change 1/2-C*((1+a.lam*1)/P) ≤ _ at hi
  nlinarith only [hRate,hi]

end Window.Location
