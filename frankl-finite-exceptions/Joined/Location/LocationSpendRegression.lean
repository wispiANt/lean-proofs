module

public import Joined.Location.BenchmarkMeshError
public import Joined.Location.EndSpendTransfer
public import Joined.Location.LocationFirstClip
public import Joined.Location.LocationStageGeometry

@[expose] public section

namespace Window.Location

open Finset Filter Asymptotics
open scoped Topology

/-- The homogeneous end-count covariance is the actual clipped
reference average, scaled by its unnormalized regression norm. -/
theorem location_end_count_covariance {s : Sequence} (hs : s.Base) (ε : ℝ) (j b : ℕ)
    (σ : Bool) (hd : 0 < (s.params j).d)
    (hf : ShiftedTest (d := (s.params j).d) (familyTest (s.family j))) :
    let a := s.params j
    let L := a.r*a.d
    let B := locationStripWidth a b σ
    0 < b → b < L → 0 < locationRegressionNorm s ε j →
    (∀ x y : Fin L, cellIndex (locationCellWidth a ε) x = cellIndex (locationCellWidth a ε) y →
      (x ∈ initialSegment L b ↔ y ∈ initialSegment L b)) →
    √(2*Real.pi)*|endCountCovariance a.d B σ
      (deletionTest (L := L) a.d (familyTest (s.family j)))| =
      ((B:ℝ)/a.r)*locationRegressionNorm s ε j*|locationStripMean s ε j b σ| := by
  intro a L B hb hbl hNorm hCell
  let g := deletionTest (L := L) a.d (familyTest (s.family j))
  let A := if σ then (initialSegment L b)ᶜ else initialSegment L b
  let N := locationRegressionNorm s ε j
  let c := √(2*Real.pi)
  have hc : 0 < c := by unfold c; positivity
  have hr : 3 ≤ a.r := (hs.1 j).1.1
  have hd' : 0 < a.d := hd
  have hdL : a.d < L := by
    change a.d < a.r*a.d
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (show 1 < a.r by omega) hd'
  have hdn : a.d ≤ a.n := (Nat.le_add_left _ _).trans (hs.1 j).1.2.2
  have hnL : a.n ≤ L := by exact_mod_cast sub_nonneg.mp (hs.1 j).2.2.1
  have hg := deletion_test_shifted hdn hnL _ hf
  have hB : (0:ℝ) < B := by
    have hB' : 0 < B := by
      unfold B locationStripWidth
      cases σ
      · exact hb
      · exact Nat.sub_pos_of_lt hbl
    exact_mod_cast hB'
  have hA : A.Nonempty := by
    apply card_pos.mp
    cases σ
    · simpa only [A,Bool.false_eq_true,ite_false,card_initialSegment hbl.le] using hb
    · simpa only [A,ite_true,card_compl,Fintype.card_fin,card_initialSegment hbl.le] using
        Nat.sub_pos_of_lt hbl
  have h := oriented_rank_covariance_bridge hd' hdL hbl.le g hg σ
    (cellIndex (locationCellWidth a ε)) hCell hA
  dsimp only at h
  rw [oriented_rank_covariance_abs_end_count hd' hdL hbl.le g hg σ] at h
  have hNormEq : (∑ x ∈ A,locationRegression s ε j x) =
      (N*(B:ℝ))*locationStripMean s ε j b σ := by
    change (∑ x ∈ A,locationRegression s ε j x) =
      (N*(B:ℝ))*((∑ x ∈ A,(1/N)*locationRegression s ε j x)/(B:ℝ))
    rw [← mul_sum]
    field_simp [hNorm.ne']
    exact (mul_div_cancel_right₀ _ hNorm.ne').symm
  change c*|endCountCovariance a.d B σ g| =
     (B:ℝ)/a.r*N*|locationStripMean s ε j b σ|
  change c*|endCountCovariance a.d B σ g| =
    (a.d:ℝ)/L*|(∑ x ∈ A,locationRegression s ε j x)| at h
  rw [h,hNormEq,abs_mul,abs_of_pos (mul_pos hNorm hB)]
  have hr' : (0:ℝ) < a.r := by exact_mod_cast (show 0 < a.r by omega)
  have hd₀ : (0:ℝ) < a.d := by exact_mod_cast hd'
  have hRate : (a.d:ℝ)/(L:ℝ) = 1/(a.r:ℝ) := by unfold L; push_cast; field_simp
  rw [hRate]
  ring

end Window.Location

namespace Window.Location

open Filter Finset Asymptotics
open scoped Topology

noncomputable def locationSpentTest (s : Sequence) (hs : s.Base) (ε : ℝ)
    (j B : ℕ) (σ : Bool) : Test (s.params j).n :=
  let a := s.params j
  let f := familyTest (s.family j)
  let i := locationExtremeSteps a ε
  let hd : a.d ≤ a.n := (Nat.le_add_left _ _).trans (hs.1 j).1.2.2
  if σ then rightEndTest i a.d hd f else leftEndTest (initialSegment a.n B) (a.n-i) a.d f

/-- Moving the first clipping intervals to the original mesh
preserves the growth and the scale of their expected counts. -/
theorem location_spend_geometry (H : Stmt_H) {s : Sequence} (hs : s.Base)
    (hCase : LocationCase s) (hf : DiffuseClose s (fun i => familyTest (s.family i)))
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000) (K : ℕ → ℕ) (hLoc : LocationWidths s K)
    (b : ℕ → ℕ) (σ : Bool)
    (hb : ∀ᶠ j in atTop, let a := s.params j; let L := a.r*a.d
      let T := (firstClipBudget hs ε j)^(-(1/4):ℝ)
      let S := (locationStripWidth a (b j) σ:ℝ)/a.r
      0 < b j ∧ b j < L ∧ T/2 ≤ S ∧ S ≤ 2*T) :
    let B j := locationStripWidth (s.params j) (b j) σ
    let S j := (B j:ℝ)/(s.params j).r
    let R j := (s.params j).p*B j
    let E j := ((s.params j).r:ℝ)*(s.params j).p
    Tendsto R atTop atTop ∧
    (∀ᶠ j in atTop, let a := s.params j
      let i := locationExtremeSteps a ε
      8*a.d ≤ a.n ∧ 0 < B j ∧ B j < a.n ∧ 2*i ≤ B j ∧
      a.d ≤ a.n-i ∧ 1 ≤ E j ∧ E j ≤ 2 ∧ S j ≤ R j ∧ R j ≤ 2*S j ∧
      R j-S j ≤ S j*a.θ ∧
      0 ≤ (i:ℝ)*a.p ∧ (i:ℝ)*a.p ≤ ε/8) := by
  intro B S R E
  obtain ⟨_,hPos,hT,hTD⟩ := location_first_clipping_scale H hs hCase hf ε hε hε₁ K hLoc
  have hn (j : ℕ) : (s.params j).n ≤ (s.params j).r*(s.params j).d := by
    exact_mod_cast sub_nonneg.mp (hs.1 j).2.2.1
  have hG : ∀ᶠ j in atTop, let a := s.params j
      let i := locationExtremeSteps a ε
      8*a.d ≤ a.n ∧ 0 < B j ∧ B j < a.n ∧ 2*i ≤ B j ∧ a.d ≤ a.n-i ∧
      1 ≤ E j ∧ E j ≤ 2 ∧ S j ≤ R j ∧ R j ≤ 2*S j ∧ R j-S j ≤ S j*a.θ ∧
      0 ≤ (i:ℝ)*a.p ∧ (i:ℝ)*a.p ≤ ε/8 := by
    filter_upwards [hb,hPos,hT.eventually_ge_atTop 2,
      hTD.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),
      hs.2.2.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
      hs.2.1.eventually_ge_atTop 16,(parameter_growth hs).2.eventually_gt_atTop 0,
      location_extreme_spend_scale hs ε hε,
      location_extreme_step_properties hs hCase ε hε hε₁,
      location_end_step_properties hs hCase ε hε hε₁] with j hj hP hTG hSmall hθ hr hd hI hStep hEnd
    let a := s.params j
    let L := a.r*a.d
    let i := locationExtremeSteps a ε
    let T := (firstClipBudget hs ε j)^(-(1/4):ℝ)
    have hr' : (0:ℝ) < a.r := by exact_mod_cast (show 0 < a.r by have h : 16 ≤ a.r := hr; omega)
    have hd' : (0:ℝ) < a.d := by exact_mod_cast hd
    have hdn : a.d ≤ a.n := (Nat.le_add_left _ _).trans (hs.1 j).1.2.2
    have hn' : (0:ℝ) < a.n := by exact_mod_cast (show 0 < a.n from hd.trans_le hdn)
    have hη := (location_stage_width_bound hs j a.n (Nat.sub_le _ _) (hn j)).1
    let η := ((L-a.n:ℕ):ℝ)/a.n
    change η ≤ a.θ at hη
    have hη₀ : 0 ≤ η := by unfold η; positivity
    have hEq : E j = 1+η := by
      unfold E Parameters.p η
      rw [Nat.cast_sub (hn j)]
      push_cast
      change (a.r:ℝ)*((a.d:ℝ)/a.n) = 1+((a.r:ℝ)*a.d-a.n)/a.n
      field_simp
      ring
    have hE₁ : 1 ≤ E j := by linarith only [hEq,hη₀]
    have hE₂ : E j ≤ 2 := by linarith only [hEq,hη,hθ]
    have hRS : R j = E j*S j := by unfold R E S; field_simp
    have hS₀ : 0 ≤ S j := by unfold S; positivity
    have hWidth : (a.r:ℝ)*a.d ≤ 2*a.n := by
      apply (div_le_iff₀ hn').1
      change (a.r:ℝ)*a.d/a.n ≤ 2
      rw [mul_div_assoc]
      exact hE₂
    have hDs : 8*a.d ≤ a.n := by
      have hR : (16:ℝ) ≤ a.r := by exact_mod_cast hr
      exact_mod_cast (show (8:ℝ)*a.d ≤ a.n by
        nlinarith only [hWidth,mul_le_mul_of_nonneg_right hR hd'.le])
    have hBB : B j < a.n := by
      have hT' : T/(a.d:ℝ) < 1/4 := hSmall
      have hT'' := (div_lt_iff₀ hd').1 hT'
      have hB' : (B j:ℝ) < (a.r:ℝ)*a.d/2 := by
        have h := (div_le_iff₀ hr').1 hj.2.2.2
        nlinarith only [h,mul_lt_mul_of_pos_right hT'' hr']
      exact_mod_cast (show (B j:ℝ) < a.n by linarith only [hB',hWidth])
    have hS₁ : 1 ≤ S j := by
      have hTG' : 2 ≤ T := hTG
      linarith only [hj.2.2.1,hTG']
    have hBi : 2*i ≤ B j := by
      have hi₁ : (i:ℝ) ≤ (ε/16)*a.r := (div_le_iff₀ hr').1 hI.2
      have hi₂ := (le_div_iff₀ hr').1 hS₁
      exact_mod_cast (show (2:ℝ)*i ≤ B j by
        nlinarith only [hi₁,hi₂,mul_le_mul_of_nonneg_right hε₁ hr'.le])
    have hB₀ : 0 < B j := by
      unfold B locationStripWidth
      cases σ
      · exact hj.1
      · exact Nat.sub_pos_of_lt hj.2.1
    have hdi : a.d ≤ a.n-i := by
      have hiT : i ≤ a.t := hStep.2.1.trans hEnd.1
      have htn := (hs.1 j).1.2.2
      omega
    have hI' : (i:ℝ)*a.p = ((i:ℝ)/a.r)*E j := by change (i:ℝ)*a.p = ((i:ℝ)/a.r)*((a.r:ℝ)*a.p); field_simp
    refine ⟨hDs,hB₀,hBB,hBi,hdi,hE₁,hE₂,?_,?_,?_,(by unfold Parameters.p; positivity),?_⟩
    · rw [hRS]
      exact le_mul_of_one_le_left hS₀ hE₁
    · rw [hRS]
      exact mul_le_mul_of_nonneg_right hE₂ hS₀
    · rw [hRS,hEq]
      nlinarith only [mul_le_mul_of_nonneg_left hη hS₀]
    · rw [hI']
      exact (mul_le_mul hI.2 hE₂ (by linarith only [hE₁]) (by positivity)).trans_eq (by ring)
  refine ⟨tendsto_atTop.2 (fun M => ?_),hG⟩
  filter_upwards [hG,hb,hT.eventually_ge_atTop (2*M)] with j hj hB hT
  have hSR : S j ≤ R j := hj.2.2.2.2.2.2.2.1
  have hLower : (firstClipBudget hs ε j)^(-(1/4):ℝ)/2 ≤ S j := hB.2.2.1
  have hT' : 2*M ≤ (firstClipBudget hs ε j)^(-(1/4):ℝ) := hT
  linarith only [hSR,hLower,hT']

end Window.Location

namespace Window.Location

open Filter Asymptotics
open scoped Topology

/-- The initial spend at each actual first-clip strip pays a fixed
positive multiple of its end average, up to little-o of the budget. -/
theorem location_spend_lower (H : Stmt_H) {s : Sequence} (hs : s.Base)
    (hCase : LocationCase s) (hf : DiffuseClose s (fun i => familyTest (s.family i)))
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000) (K : ℕ → ℕ) (hLoc : LocationWidths s K)
    (b : ℕ → ℕ) (σ : Bool)
    (hb : ∀ᶠ j in atTop, let a := s.params j; let L := a.r*a.d
      let T := (firstClipBudget hs ε j)^(-(1/4):ℝ)
      let S := (locationStripWidth a (b j) σ:ℝ)/a.r
      0 < b j ∧ b j < L ∧ T/2 ≤ S ∧ S ≤ 2*T ∧
      (∀ x y : Fin L, cellIndex (locationCellWidth a ε) x = cellIndex (locationCellWidth a ε) y →
        (x ∈ initialSegment L (b j) ↔ y ∈ initialSegment L (b j)))) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, let a := s.params j
      let f := familyTest (s.family j)
      let F := locationSpentTest s hs ε j (locationStripWidth a (b j) σ) σ
      (ε/(128*√(2*Real.pi)))*|locationStripMean s ε j (b j) σ|-δ*firstClipBudget hs ε j ≤
      expectation (slice a.n a.d) F-expectation (slice a.n a.d) f := by
  intro δ hδ
  let A j := firstClipBudget hs ε j
  let B j := locationStripWidth (s.params j) (b j) σ
  let S j := (B j:ℝ)/(s.params j).r
  let R j := (s.params j).p*B j
  let k j := locationExtremeSteps (s.params j) ε
  let a₀ := √(2*Real.pi)
  have ha₀ : 0 < a₀ := by unfold a₀; positivity
  obtain ⟨_,hA,hT,_⟩ := location_first_clipping_scale H hs hCase hf ε hε hε₁ K hLoc
  obtain ⟨hR,hG⟩ := location_spend_geometry H hs hCase hf ε hε hε₁ K hLoc b σ
    (hb.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
  have ht := first_clip_tail_budget hA hT (show ∀ᶠ j in atTop, (A j)^(-(1/4):ℝ)/2 ≤ R j from
    (hb.and hG).mono fun _ h => h.1.2.2.1.trans h.2.2.2.2.2.2.2.2.1)
  have hl := first_clip_likelihood_error hR (ε/8)
    (hG.mono fun _ h => h.2.2.2.2.2.2.2.2.2.2)
  have hN := (location_reference_properties hs hCase hf ε hε hε₁).1.eventually
    (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num))
  have hθ := benchmark_mesh_error_little_o hs hCase δ hδ
  filter_upwards [hG,hb,hA,hR.eventually_ge_atTop 1,hl,hN,hθ,ht.bound hδ,
    (location_benchmark_scale_limit hs hCase).2,location_end_tests_valid hs hCase hf ε hε hε₁,
    location_extreme_spend_scale hs ε hε,(parameter_growth hs).2.eventually_gt_atTop 0] with
    j hG hb hA hR hl hN hθ hT hz hV hSpend hd
  let a := s.params j
  let L := a.r*a.d
  let i := k j
  let f := familyTest (s.family j)
  let E := |locationStripMean s ε j (b j) σ|
  let W := 3*√(R j)*Real.exp (-(1/8:ℝ)*(R j)^(1/3:ℝ))
  let N := locationRegressionNorm s ε j
  let e := (i:ℝ)/a.r
  obtain ⟨hDen,hB,hBn,hiB,hdi,_,_,hSR,hRS,hGap,_,_⟩ := hG
  have hn : a.n ≤ L := by exact_mod_cast sub_nonneg.mp (hs.1 j).2.2.1
  have hNF : (1/2:ℝ) ≤ N := (show (1/2:ℝ) < N from hN).le
  have hH := location_end_count_covariance hs ε j (b j) σ hd (hf.1 j)
    hb.1 hb.2.1 ((by norm_num : (0:ℝ) < 1/2).trans_le hNF) hb.2.2.2.2
  have hr : (0:ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 j).1.1)
  have hBr : (0:ℝ) < B j := by exact_mod_cast hB
  have hS : 0 < S j := div_pos hBr hr
  have hR₀ : 0 < R j := zero_lt_one.trans_le hR
  have hW : 0 ≤ W := by unfold W; positivity
  have he : 0 ≤ e := by unfold e; positivity
  have hYu : (s.params j).locationZ ≤ A j := by
    apply le_add_of_nonneg_left
    apply sub_nonneg.mpr
    unfold HomogeneousSequence.average expectation
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum hV.2.2.1) (Nat.cast_nonneg _)
  have hθ' : a.θ ≤ δ*A j := by
    rw [abs_of_pos (Sequence.theta_pos hs j),abs_of_pos hz] at hθ
    exact hθ.trans (mul_le_mul_of_nonneg_left hYu hδ.le)
  have hTail : W ≤ δ*R j*A j := by
    change ‖W/R j‖ ≤ δ*‖A j‖ at hT
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hW hR₀.le),abs_of_pos hA] at hT
    exact ((div_le_iff₀ hR₀).1 hT).trans_eq (by ring)
  have hError : (R j-S j)+W ≤ 3*δ*A j*S j := by
    have h₁ := hGap.trans (mul_le_mul_of_nonneg_left hθ' hS.le)
    have h₂ := hTail.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hRS hδ.le) hA.le)
    linarith only [h₁,h₂]
  have he₀ : ε/32 ≤ e := hSpend.1
  have he₁ : e ≤ 1/16 := hSpend.2.trans (by linarith only [hε₁])
  have hEN : (1/2)*E ≤ N*E := mul_le_mul_of_nonneg_right hNF (abs_nonneg _)
  have hSc : (i:ℝ)/(2*(B j:ℝ))*S j = e/2 := by
    change (i:ℝ)/(2*(B j:ℝ))*((B j:ℝ)/a.r) = ((i:ℝ)/a.r)/2
    field_simp
  have hObs := end_spend_from_embedded_covariance hd hDen hn hB hBn hiB hdi σ f (hf.1 j) hR
    hl
  change (i:ℝ)/(2*(B j:ℝ))*(|endCountCovariance a.d (B j) σ (deletionTest (L := L) a.d f)|-
    (R j-(a.d:ℝ)/L*B j)-W) ≤ _ at hObs
  have hRatio : (a.d:ℝ)/(L:ℝ)*B j = S j := by
    have hd' : (0:ℝ) < a.d := by exact_mod_cast hd
    unfold L S
    change (a.d:ℝ)/((a.r*a.d:ℕ):ℝ)*B j = (B j:ℝ)/a.r
    rw [Nat.cast_mul]
    field_simp
  have hRaw : |endCountCovariance a.d (B j) σ (deletionTest (L := L) a.d f)| =
      S j*(N*E/a₀) := by
    change a₀*|endCountCovariance a.d (B j) σ (deletionTest (L := L) a.d f)| = S j*N*E at hH
    apply (mul_left_cancel₀ ha₀.ne')
    rw [hH]
    field_simp
  rw [hRatio,hRaw] at hObs
  have hPay : (e/2)*(N*E/a₀) - (e/2)*(3*δ*A j) ≤
      expectation (slice a.n a.d) (locationSpentTest s hs ε j (B j) σ)-
        expectation (slice a.n a.d) f := by
    have hp := mul_le_mul_of_nonneg_left (sub_le_sub_left hError (S j*(N*E/a₀)))
      (show 0 ≤ (i:ℝ)/(2*(B j:ℝ)) by positivity)
    have hLeft : (i:ℝ)/(2*(B j:ℝ))*(S j*(N*E/a₀)-3*δ*A j*S j) =
        (e/2)*(N*E/a₀)-(e/2)*(3*δ*A j) := by
      rw [show S j*(N*E/a₀)-3*δ*A j*S j = S j*(N*E/a₀-3*δ*A j) by ring,
        ← mul_assoc,hSc,mul_sub]
    rw [hLeft] at hp
    have hObs' : (i:ℝ)/(2*(B j:ℝ))*(S j*(N*E/a₀)-(R j-S j)-W) ≤
        expectation (slice a.n a.d) (locationSpentTest s hs ε j (B j) σ)-
          expectation (slice a.n a.d) f := hObs
    rw [sub_sub] at hObs'
    exact hp.trans hObs'
  have hMain : ε/(128*a₀)*E ≤ (e/2)*(N*E/a₀) := by
    have he' : ε/64 ≤ e/2 := by linarith only [he₀]
    have he'' := mul_le_mul he' (div_le_div_of_nonneg_right hEN ha₀.le)
      (div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) ha₀.le) (by positivity : 0 ≤ e/2)
    exact (show ε/(128*a₀)*E = (ε/64)*(1/2*E/a₀) by ring).le.trans he''
  have hSmall : (e/2)*(3*δ*A j) ≤ δ*A j := by
    have h := mul_le_mul_of_nonneg_right he₁ (mul_nonneg hδ.le hA.le)
    linarith only [h,mul_nonneg hδ.le hA.le]
  exact (sub_le_sub hMain hSmall).trans hPay

end Window.Location
