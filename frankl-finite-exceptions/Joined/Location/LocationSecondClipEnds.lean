module

public import Joined.Location.LocationClippingAverages
public import Joined.Location.LocationSecondClipScale

@[expose] public section

namespace Window.Location

open Filter Finset Asymptotics
open scoped Topology

/-- The larger second spend still has vanishing likelihood error on any
strip whose rank mean is comparable to P^(1/4). -/
theorem location_second_clip_likelihood {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (ε : ℝ) (hε₁ : ε ≤ 1/1000) {K : ℕ → ℕ} (hLoc : LocationWidths s K) {S : ℕ → ℝ}
    (hS : ∀ᶠ i in atTop, ((Split.pure (s.params i) (K i)).P)^(1/4:ℝ)/2 ≤ S i) :
    ∀ᶠ i in atTop, let a := s.params i; let e := (locationSecondSpend a:ℝ)/a.r
      4*e/(S i)^(1/3:ℝ)+8*e^2/S i ≤ 1/2 ∧ 2*e ≤ S i := by
  let P i := (Split.pure (s.params i) (K i)).P
  let T i := (P i)^(1/4:ℝ)
  have ht := (location_second_clipping_scale hs hCase hLoc).1
  have hSmall := (second_clip_likelihood_error hs hCase hLoc).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))
  have hl := location_lam_eventually_above_two_thirds hCase
  filter_upwards [hS,ht.eventually_ge_atTop 4,hSmall,hl,location_second_spend_scale hs hCase ε hε₁]
      with i hi hTi hE hL hStep
  let a := s.params i
  let e := (locationSecondSpend a:ℝ)/a.r
  have hT : 4 ≤ T i := hTi
  have hT₀ : 0 < T i := by linarith only [hT]
  have hs₀ : 0 < S i := (half_pos hT₀).trans_le hi
  have hLam0 : 0 < a.lam := (by norm_num : (0:ℝ) < 67/100).trans_le hL
  have he : e ≤ a.lam/4 := hStep.2.2.2.2
  have he₀ : 0 ≤ e := by unfold e; positivity
  have hTS : T i≤ 2*S i := by linarith only [hi]
  have hRoots : (T i)^(1/3:ℝ) ≤ 2*(S i)^(1/3:ℝ) := by
    refine (Real.rpow_le_rpow hT₀.le hTS (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hs₀.le]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1/3:ℝ) ≤ 1))
      (Real.rpow_nonneg hs₀.le _)
  have hR₀ : 0 < (S i)^(1/3:ℝ) := Real.rpow_pos_of_pos hs₀ _
  have hR₁ : 0 < (T i)^(1/3:ℝ) := Real.rpow_pos_of_pos hT₀ _
  have hFrequency : 4*a.lam/(T i)^(1/3:ℝ)+8*a.lam^2/(T i) < 1/8 := hE
  have hQ : 8*a.lam^2/T i < 1/8 :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ 4*a.lam/(T i)^(1/3:ℝ))).trans_lt hFrequency
  have h₁ : 4*e/(S i)^(1/3:ℝ) ≤ 2*(4*a.lam/(T i)^(1/3:ℝ)) := by
    have he' : e ≤ a.lam := he.trans (by linarith only [hLam0])
    have hLe : 4*e/(S i)^(1/3:ℝ) ≤ (4*a.lam)/(S i)^(1/3:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he' (by norm_num)) hR₀.le
    refine hLe.trans ?_
    have heq : 2*(4*a.lam/(T i)^(1/3:ℝ)) = (4*a.lam)/((T i)^(1/3:ℝ)/2) := by
      field_simp
    rw [heq]
    have hd : (T i)^(1/3:ℝ)/2 ≤ (S i)^(1/3:ℝ) := (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).2
      (by rwa [mul_comm])
    exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hLam0.le) (half_pos hR₁) hd
  have h₂ : 8*e^2/S i ≤ 2*(8*a.lam^2/T i) := by
    have he' : e ≤ a.lam := he.trans (by linarith only [hLam0])
    have hSq : e^2 ≤ a.lam^2 := (sq_le_sq₀ he₀ hLam0.le).2 he'
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (by norm_num)) hs₀.le).trans ?_
    have heq : 2*(8*a.lam^2/T i) = (8*a.lam^2)/(T i/2) := by field_simp
    rw [heq]
    exact div_le_div_of_nonneg_left (by positivity) (half_pos hT₀) hi
  have hLamT : a.lam ≤ T i := by
    have h := (div_lt_iff₀ hT₀).1 hQ
    by_contra! hh
    have h' : T i ≤ a.lam^2 := by
      have hLam1 : 1 ≤ a.lam := by linarith only [hT,hh]
      simpa only [one_mul,pow_two] using mul_le_mul hLam1 hh.le hT₀.le hLam0.le
    linarith only [h,h',hT]
  exact ⟨by linarith only [hFrequency,h₁,h₂],by linarith only [he,hLamT,hi]⟩

/-- The second clipping tail costs little-o of one inverse root rank. -/
theorem location_second_clip_tail {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) {S : ℕ → ℝ}
    (hS : ∀ᶠ i in atTop, ((Split.pure (s.params i) (K i)).P)^(1/4:ℝ)/2 ≤ S i) :
    IsLittleO atTop (fun i => 3*√(S i)*Real.exp (-(1/8:ℝ)*(S i)^(1/3:ℝ))/S i)
      (fun i => ((Split.pure (s.params i) (K i)).P)⁻¹) := by
  let P i := (Split.pure (s.params i) (K i)).P
  have hT := (location_second_clipping_scale hs hCase hLoc).1
  have hS' : Tendsto S atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [hS,hT.eventually_ge_atTop (2*M)] with i hi hTi
    have he : 2*M ≤ (P i)^(1/4:ℝ) := hTi
    linarith only [hi,he]
  have hP : Tendsto P atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (location_rank_tendsto hs hCase hLoc))
  refine (clipping_tail_isLittleO hS' 4).trans_isBigO (IsBigO.of_bound 16 ?_)
  filter_upwards [hS,hP.eventually_gt_atTop 0,hS'.eventually_gt_atTop 0] with i hi hp hs₀
  change ‖(S i)^(-4:ℝ)‖ ≤ 16*‖(P i)⁻¹‖
  simp only [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),abs_of_pos (Real.rpow_pos_of_pos hs₀ _)]
  have hp' : (0:ℝ) < (P i)^(1/4:ℝ) := Real.rpow_pos_of_pos hp _
  refine (Real.rpow_le_rpow_of_nonpos (half_pos hp') hi (by norm_num : (-4:ℝ) ≤ 0)).trans_eq ?_
  change ((P i)^(1/4:ℝ)/2)^(-4:ℝ) = _
  rw [Real.div_rpow hp'.le (by norm_num),← Real.rpow_mul hp.le,
    show (1/4:ℝ)*(-4) = -1 by norm_num,Real.rpow_neg_one,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_ofNat]
  norm_num
  ring

end Window.Location

namespace Window.Location

open Filter Finset Asymptotics
open scoped Topology

/-- At the second clipping scale the actual regression averages are
O(1/P) once the capped gain is O(lambda/P). -/
theorem location_second_clip_end_average {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i)))
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000) (K : ℕ → ℕ) (hLoc : LocationWidths s K)
    (C₀ : ℝ) (hC₀ : 0 < C₀)
    (hY : ∀ᶠ j in atTop, locationGain hs ε j ≤
      C₀*(s.params j).lam/(Split.pure (s.params j) (K j)).P)
    (b : ℕ → ℕ) (σ : Bool)
    (hb : ∀ᶠ j in atTop, let a := s.params j; let L := a.r*a.d
      let q := locationCellWidth a ε
      0 < b j ∧ b j < L ∧
      ((Split.pure a (K j)).P)^(1/4:ℝ)/2 ≤ (locationStripWidth a (b j) σ:ℝ)/a.r ∧
      (∀ x y : Fin L, cellIndex q x = cellIndex q y →
        (x ∈ initialSegment L (b j) ↔ y ∈ initialSegment L (b j)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
      |locationStripMean s ε j (b j) σ| ≤ C/((Split.pure (s.params j) (K j)).P) := by
  let P j := (Split.pure (s.params j) (K j)).P
  let S j := (locationStripWidth (s.params j) (b j) σ:ℝ)/(s.params j).r
  let e j := (locationSecondSpend (s.params j):ℝ)/(s.params j).r
  let c := √(2*Real.pi)
  have hc : 0 < c := by unfold c; positivity
  have hS := hb.mono fun j hj =>
    (show (P j)^(1/4:ℝ)/2 ≤ S j from hj.2.2.1)
  have hT := (location_second_clipping_scale hs hCase hLoc).1
  have hS₀ : ∀ᶠ j in atTop, 1 ≤ S j := by
    filter_upwards [hS,hT.eventually_ge_atTop 2] with j hj ht
    have he : 2 ≤ (P j)^(1/4:ℝ) := ht
    linarith only [hj,he]
  have hError := location_second_clip_likelihood hs hCase ε hε₁ hLoc hS
  have hTail := location_second_clip_tail hs hCase hLoc hS
  have hN := (location_reference_properties hs hCase hf ε hε hε₁).1
    |>.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ)<1))
  let C := 32*c*C₀+2*c
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [hb,hY,hS₀,hError,hTail.bound (show (0:ℝ) < 1 by norm_num),hN,
    location_second_spend_scale hs hCase ε hε₁,hs.2.1.eventually_ge_atTop 8,
    (parameter_growth hs).2.eventually_gt_atTop 0,location_lam_eventually_above_two_thirds hCase,
    (location_rank_tendsto hs hCase hLoc).eventually_gt_atTop 0]
        with j hj hy hSj hL hTailj hNj hStep hr hd hLam hK
  let a := s.params j
  let k := locationSecondSpend a
  let B := locationStripWidth a (b j) σ
  have hP : 0 < P j := Real.sqrt_pos.mpr (by exact_mod_cast hK)
  have hr₀ : (0:ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 8).trans_le hr)
  have hLam₀ : 0 < a.lam := (by norm_num : (0:ℝ) < 67/100).trans_le hLam
  have hI : 2*k ≤ B := by
    have he : 2*e j ≤ (B:ℝ)/(a.r:ℝ) := hL.2
    change 2*((k:ℝ)/a.r) ≤ (B:ℝ)/a.r at he
    rw [← mul_div_assoc] at he
    exact_mod_cast (div_le_div_iff_of_pos_right hr₀).mp he
  have he₀ : 0 < e j := (by positivity : 0 < a.lam/8).trans_le hStep.2.2.2.1
  have hW := location_stripped_reference_bound hs ε j (hf.1 j) hr hd (b j) k σ
    hj.1 hj.2.1 hStep.1 hStep.2.1 hStep.2.2.1 hI hSj hNj.le hj.2.2.2 hL.1
  let W := 3*√(S j)*Real.exp (-(1/8:ℝ)*(S j)^(1/3:ℝ))/S j
  have hW₀ : 0 ≤ W := by unfold W; exact div_nonneg (by positivity) (zero_le_one.trans hSj)
  have hWT : W ≤ (P j)⁻¹ := by
    change ‖W‖ ≤ 1*‖(P j)⁻¹‖ at hTailj
    simpa only [Real.norm_eq_abs,abs_of_nonneg hW₀,abs_of_pos (inv_pos.mpr hP),one_mul] using hTailj
  have hY' : 4*c*locationGain hs ε j/(e j) ≤ (32*c*C₀)/(P j) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy (by positivity)) he₀.le).trans ?_
    refine (div_le_div_of_nonneg_left (a := 4*c*(C₀*a.lam/P j)) (by positivity)
      (div_pos hLam₀ (by norm_num)) hStep.2.2.2.1).trans_eq ?_
    field_simp
    ring
  change |locationStripMean s ε j (b j) σ| ≤ C/(P j)
  refine hW.trans ((add_le_add hY' (mul_le_mul_of_nonneg_left hWT (by positivity))).trans_eq ?_)
  unfold C
  rw [← one_div,mul_one_div,← add_div]

end Window.Location
