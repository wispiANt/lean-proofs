module

public import Joined.Location.Conclusion
public import Joined.Location.LocationCanonicalPrefix
public import Joined.Location.LocationPrefixSaturation

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

private theorem negative_prefix_distance_ordered {L m n : ℕ} (hm : 0 < m)
    (hmn : m ≤ n) (hn : n < L) (r : ℝ) (hr : 0 < r) :
    (∑ x,(normalizedNegativePrefix L m r x-normalizedNegativePrefix L n r x)^2)/r ≤
      2*((1-(m:ℝ)/n)/(1-(m:ℝ)/L)) := by
  have h := normalized_prefix_distance_sq hm hmn hn
  let V (m : ℕ) := (m:ℝ)*(1-(m:ℝ)/L)
  have he (x : Fin L) :
      (normalizedNegativePrefix L m r x-normalizedNegativePrefix L n r x)^2 =
      r*(prefixCoeff L m x/√(V m)-prefixCoeff L n x/√(V n))^2 := by
    have he : normalizedNegativePrefix L m r x-normalizedNegativePrefix L n r x =
        -√r*(prefixCoeff L m x/√(V m)-prefixCoeff L n x/√(V n)) := by
      unfold normalizedNegativePrefix V
      ring
    rw [he,mul_pow,neg_pow_two,Real.sq_sqrt hr.le]
  simp only [he,← mul_sum,mul_div_cancel_left₀ _ hr.ne']
  exact h

/-- When the chosen and canonical prefix widths have close ratios,
their normalized score vectors have small squared distance. -/
theorem negative_prefix_distance_of_ratio {L m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmL : m < L) (hnL : n < L) (hQuarter : (n:ℝ) ≤ 3*L/4)
    (r : ℝ) (hr : 0 < r) :
    (∑ x,(normalizedNegativePrefix L m r x-normalizedNegativePrefix L n r x)^2)/r ≤
      8*|(m:ℝ)/n-1| := by
  have hL : (0:ℝ) < L := by exact_mod_cast (hn.trans hnL)
  have hQuarter' : (n:ℝ)/L ≤ 3/4 := (div_le_iff₀ hL).2 (by linarith only [hQuarter])
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rcases le_total m n with h|h
  · have hm' : (m:ℝ) ≤ n := by exact_mod_cast h
    have hx : (m:ℝ)/L ≤ 3/4 := (div_le_div_of_nonneg_right hm' hL.le).trans hQuarter'
    have h₀ : 0 ≤ 1-(m:ℝ)/n := sub_nonneg.mpr ((div_le_one hn').2 hm')
    refine (negative_prefix_distance_ordered hm h hnL r hr).trans ?_
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one hn').2 hm')),neg_sub,← mul_div_assoc]
    apply (div_le_iff₀ (by linarith only [hx] : 0 < 1-(m:ℝ)/L)).2
    nlinarith only [mul_le_mul_of_nonneg_right hx h₀]
  · have hnm : (n:ℝ) ≤ m := by exact_mod_cast h
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have h₀ : 0 ≤ 1-(n:ℝ)/m := sub_nonneg.mpr ((div_le_one hm').2 hnm)
    have hRat : 1-(n:ℝ)/m ≤ (m:ℝ)/n-1 := by
      have hEq : 1-(n:ℝ)/m = ((m:ℝ)-n)/m := by field_simp
      rw [hEq,show (m:ℝ)/n-1 = ((m:ℝ)-n)/n by field_simp]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hnm) hn' hnm
    have hSym : (∑ x,(normalizedNegativePrefix L m r x-normalizedNegativePrefix L n r x)^2) =
        ∑ x,(normalizedNegativePrefix L n r x-normalizedNegativePrefix L m r x)^2 := by
      exact sum_congr rfl fun x _ => by ring
    rw [hSym,abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hn').2 (by simpa only [one_mul] using hnm)))]
    refine (negative_prefix_distance_ordered hn h hmL r hr).trans ?_
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith only [hQuarter'] : 0 < 1-(n:ℝ)/L)).2
    have h₁ : 0 ≤ (m:ℝ)/n-1 := h₀.trans hRat
    nlinarith only [hRat,mul_le_mul_of_nonneg_right hQuarter' h₁]

/-- The canonical absolute width has the asymptotically optimal
relative width on the homogeneous mesh as well. -/
theorem location_canonical_homogeneous_width {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    Tendsto (fun i => let a := s.params i
      ((width a (K i):ℝ)/((a.r*a.d:ℕ):ℝ))/a.locationX) atTop (𝓝 1) := by
  let n i := (s.params i).n
  let L i := (s.params i).r*(s.params i).d
  have hn (i : ℕ) : n i ≤ L i := by exact_mod_cast sub_nonneg.mp (hs.1 i).2.2.1
  have hη := (location_stage_width_limits hs (m := n) (.of_forall fun i =>
    ⟨Nat.sub_le _ _,hn i⟩)).1
  have hQ : Tendsto (fun i => (n i:ℝ)/(L i:ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ)) (f := atTop)).add hη
    rw [add_zero] at h
    apply (by simpa only [inv_one] using h.inv₀ one_ne_zero :
      Tendsto (fun i => (1+((L i-n i:ℕ):ℝ)/n i)⁻¹) atTop (𝓝 1)).congr'
    filter_upwards [(parameter_growth hs).2.eventually_gt_atTop 0] with i hd
    have hd' : 0 < (s.params i).d := hd
    have ht := (hs.1 i).1.2.2
    have hn' : (0:ℝ) < n i := by exact_mod_cast (show 0 < n i by unfold n; omega)
    have hL' : (0:ℝ) < L i := hn'.trans_le (by exact_mod_cast hn i)
    rw [Nat.cast_sub (hn i)]
    field_simp [hL'.ne']
    ring
  apply (by simpa only [one_mul] using hLoc.2.mul hQ :
      Tendsto (fun i => ((width (s.params i) (K i):ℝ)/(s.params i).locationWidth)*
        ((n i:ℝ)/(L i:ℝ))) atTop (𝓝 1)).congr'
  filter_upwards [location_parameters_positive hs hCase,(parameter_growth hs).2.eventually_gt_atTop 0] with i hi hd
  have hn' : (0:ℝ) < n i := by
    have ht := (hs.1 i).1.2.2
    exact_mod_cast (show 0 < n i by unfold n; omega)
  have hx : 0 < (s.params i).locationX := div_pos hi.1 (add_pos hi.1 (hi.1.trans_le hi.2))
  change (width (s.params i) (K i):ℝ)/(s.params i).locationWidth*((n i:ℝ)/(L i:ℝ)) =
    _/((s.params i).locationX)
  unfold Parameters.locationWidth
  change (width (s.params i) (K i):ℝ)/((s.params i).locationX*n i)*((n i:ℝ)/(L i:ℝ)) = _
  change _ = (width (s.params i) (K i):ℝ)/(L i:ℝ)/(s.params i).locationX
  field_simp

private theorem homogeneous_score_distance {r d : ℕ} (hr : 0 < r) (hd : 2 ≤ d)
    (v w : Fin (r*d) → ℝ) (hv : ∑ x,v x = 0) (hw : ∑ x,w x = 0) :
    expectation (slice (r*d) d) (fun X => (score v X-score w X)^2) ≤
      (∑ x,(v x-w x)^2)/(r:ℝ) := by
  let L := r*d
  let u (x : Fin L) := v x-w x
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdl : d ≤ L := Nat.le_mul_of_pos_left _ hr
  have hu : ∑ x,u x = 0 := by unfold u; rw [sum_sub_distrib,hv,hw,sub_self]
  have h := centered_slice_second_moment (univ : Row L) u hd (by simpa using hdl) hu
  have hS : (0:ℝ) < (slice L d).card := by
    rw [slice,card_powersetCard,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hdl
  have he (X : Row L) : score v X-score w X = score u X := by
    unfold score u
    rw [sum_sub_distrib]
  simp only [card_univ,Fintype.card_fin] at h
  simp only [he,expectation,u]
  change (∑ X ∈ slice L d,(score u X)^2)/(slice L d).card ≤ _
  apply (div_le_iff₀ hS).2
  have hRate : (d:ℝ)/(L:ℝ) = 1/(r:ℝ) := by unfold L; rw [Nat.cast_mul]; field_simp
  change (∑ X ∈ slice L d,(score u X)^2) ≤
    ((slice L d).card:ℝ)*((d:ℝ)/L)*(∑ x,(u x)^2) at h
  rw [hRate] at h
  change _ ≤ (∑ x,(u x)^2)/(r:ℝ)*(slice L d).card
  exact h.trans_eq (by ring)

end Window.Location

namespace Window.Location

open Filter Finset LastTools
open scoped Topology

/-- The family approaches the canonical prefix halfspace pulled
back from the homogeneous mesh. The inflation may be fixed
separately for each requested error tolerance. -/
theorem location_canonical_score_fit (H : Stmt_H) {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i))) (K : ℕ → ℕ) (hLoc : LocationWidths s K) :
    Tendsto (fun i => let a := s.params i
      let e := normalizedNegativePrefix (a.r*a.d) (width a (K i)) a.r
      testDistance a.d (familyTest (s.family i)) (insertionTest (halfspaceScore e)))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro e he
  let δ := e/64
  let ζ := e*δ^2/8
  let t := min 1 ζ/1000
  let η := t^2/2
  have hδ : 0 < δ := by unfold δ; positivity
  have hζ : 0 < ζ := by unfold ζ; positivity
  have ht : 0 < t := div_pos (lt_min zero_lt_one hζ) (by norm_num)
  have ht₁ : t ≤ 1/1000 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have htζ : t ≤ ζ/1000 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hη : 0 < η := by unfold η; positivity
  have hη₁ : η ≤ 1/64 := by
    unfold η
    nlinarith only [ht₁, mul_nonneg ht.le (sub_nonneg.mpr ht₁)]
  have htEq : √(2*η) = t := by
    rw [show 2*η = t^2 by unfold η; ring,Real.sqrt_sq ht.le]
  obtain ⟨v,hV,hMax,hFit,hWidth⟩ := location_prefix_saturation H hs hCase hf K hLoc η hη hη₁
  have hE := location_path_reference_energy hs v (hV.mono fun _ hi => hi.2.2)
  have hDim : ∀ᶠ i in atTop, let a := s.params i; 2*a.d ≤ a.r*a.d := by
    exact .of_forall fun i => Nat.mul_le_mul_right _ ((by decide : 2 ≤ 3).trans (hs.1 i).1.1)
  have hBall := diffuse_small_ball v ((hV.and hDim).mono fun _ hi => ⟨hi.2,hi.1.2.1⟩) hE hMax
  have hRatio := (location_canonical_homogeneous_width hs hCase hLoc).eventually
    (Metric.ball_mem_nhds (1:ℝ) ht)
  have hNear := location_prefix_mean hs hCase hLoc
  filter_upwards [hWidth,hFit.eventually (gt_mem_nhds (show 0 < e/4 by positivity)),hV,hBall δ hδ,
    hRatio,hNear,location_parameters_positive hs hCase,(parameter_growth hs).2.eventually_ge_atTop 2] with
    i hWidth hFit hV hBall hRatio hNear hAB hd
  let a := s.params i
  let L := a.r*a.d
  let m := width a (K i)
  let w := normalizedNegativePrefix L m a.r
  have hr : 0 < a.r := (by decide : 0 < 3).trans_le (hs.1 i).1.1
  have hr' : (0:ℝ) < a.r := by exact_mod_cast hr
  have hd' : 2 ≤ a.d := hd
  have hL : 0 < L := Nat.mul_pos hr (by omega)
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hn : a.n ≤ L := by exact_mod_cast sub_nonneg.mp (hs.1 i).2.2.1
  have hdn : a.d ≤ a.n := (Nat.le_add_left _ _).trans (hs.1 i).1.2.2
  have hm₀ : 0 < m := (zero_lt_one.trans_le (hs.1 i).1.2.1).trans_le (Nat.le_add_right _ _)
  have hm : (m:ℝ) ≤ 3*(L:ℝ)/4 := by
    have h : (m:ℝ) ≤ 3*a.n/4 := hNear.1
    have hn' : (a.n:ℝ) ≤ L := by exact_mod_cast hn
    linarith only [h,hn']
  have hmL : m < L := by exact_mod_cast (show (m:ℝ) < L by linarith only [hm,hL'])
  obtain ⟨q,hq₀,hqL,hq,hVq⟩ := hWidth
  rw [htEq] at hq
  let w' := normalizedNegativePrefix L q a.r
  let X := a.locationX
  let a₀ := ((m:ℝ)/(L:ℝ))/X
  let b₀ := ((q:ℝ)/(L:ℝ))/X
  have hX : 0 < X := div_pos hAB.1 (add_pos hAB.1 (hAB.1.trans_le hAB.2))
  have ha : |a₀-1| ≤ t := (show dist a₀ 1 < t from hRatio).le
  have hb : |b₀-1| ≤ 12*t := hq
  have ha' : 1/2 ≤ a₀ := by linarith only [(abs_le.mp ha).1,ht₁]
  have ha₀ : 0 < a₀ := (by norm_num : (0:ℝ) < 1/2).trans_le ha'
  have hRat : |(q:ℝ)/m-1| ≤ 26*t := by
    have hm' : (0:ℝ) < m := by exact_mod_cast hm₀
    have heq : (q:ℝ)/m-1 = ((b₀-1)-(a₀-1))/a₀ := by
      unfold a₀ b₀
      field_simp
      ring
    rw [heq,abs_div,abs_of_pos ha₀]
    apply (div_le_iff₀ ha₀).2
    refine (abs_sub _ _).trans ?_
    have h := mul_le_mul_of_nonneg_left ha' (show 0 ≤ 26*t by positivity)
    linarith only [ha,hb,h]
  have hDir := (negative_prefix_distance_of_ratio hq₀ hm₀ hqL hmL hm (a.r:ℝ) hr').trans
    (mul_le_mul_of_nonneg_left hRat (by norm_num : (0:ℝ) ≤ 8))
  have hEnergy : (∑ x,(v i x-w x)^2)/(a.r:ℝ) ≤ ζ := by
    have hPt (x : Fin L) : (v i x-w x)^2 ≤ 2*(v i x-w' x)^2+2*(w' x-w x)^2 := by
      nlinarith only [sq_nonneg ((v i x-w' x)-(w' x-w x))]
    have hSum := div_le_div_of_nonneg_right
      (sum_le_sum (s := (univ : Finset (Fin L))) fun x _ => hPt x) hr'.le
    simp only [sum_add_distrib,← mul_sum,add_div,mul_div_assoc] at hSum
    have hSmall : 4*η+416*t ≤ ζ := by
      unfold η
      nlinarith only [htζ,ht₁,mul_nonneg ht.le (sub_nonneg.mpr ht₁)]
    exact hSum.trans (by linarith only [hVq,hDir,hSmall])
  have hMoment := (homogeneous_score_distance hr hd (v i) w hV.2.1
    (normalized_negative_prefix_centered hL hmL.le (a.r:ℝ))).trans hEnergy
  have hHalf := halfspace_l1_transfer (slice L a.d) (score (v i)) (score w) δ hδ
  have hDelta : testDistance a.d (halfspaceScore (v i)) (halfspaceScore w) ≤ e/4 := by
    refine hHalf.trans ?_
    have hM := div_le_div_of_nonneg_right hMoment (sq_nonneg δ)
    have hE : ζ/δ^2 = e/8 := by unfold ζ; field_simp
    have hB : 8*δ = e/8 := by unfold δ; ring
    linarith only [hBall,hM,hE,hB]
  have hDist := (insertion_test_distance_le hdn hn (halfspaceScore (v i)) (halfspaceScore w)).trans hDelta
  have hFinal := test_distance_triangle (d := a.d) (familyTest (s.family i)) (insertionTest (halfspaceScore (v i)))
    (insertionTest (halfspaceScore w))
  change dist (testDistance a.d (familyTest (s.family i)) (insertionTest (halfspaceScore w))) 0 < e
  have hNon : 0 ≤ testDistance a.d (familyTest (s.family i)) (insertionTest (halfspaceScore w)) := by
    unfold testDistance expectation
    exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hNon]
  change testDistance a.d (familyTest (s.family i)) (insertionTest (halfspaceScore w)) < e
  have hFit' : testDistance a.d (familyTest (s.family i)) (insertionTest (halfspaceScore (v i))) < e/4 := hFit
  linarith only [hFinal,hFit',hDist,he]

/-- Theorem 19.1 follows independently of the precision statement
by applying the location payment and its prefix equality case. -/
theorem location_theorem (H : Stmt_H) : Stmt_19_1 := by
  intro s hs hCase hf K hLoc
  have hFit := location_canonical_score_fit H hs hCase hf K hLoc
  have hCan := location_canonical_prefix_pullback hs hCase hLoc
  have hAgreement : Tendsto (fun i => testDistance (s.params i).d (familyTest (s.family i))
      (familyTest (block (s.params i) (K i)))) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => by unfold testDistance expectation; positivity) _
      (by simpa only [add_zero] using hFit.add hCan)
    exact .of_forall fun i => test_distance_triangle (familyTest (s.family i))
      (insertionTest (halfspaceScore (normalizedNegativePrefix ((s.params i).r*(s.params i).d)
        (width (s.params i) (K i)) (s.params i).r))) (familyTest (block (s.params i) (K i)))
  apply location_of_agreement s K
  · exact .of_forall fun i X hX => mem_slice.mpr ((hs.1 i).2.2.2.2.2.1.1 X hX)
  · exact hAgreement
  · refine ⟨1/4,by norm_num,?_⟩
    filter_upwards [(location_block_density_limit hs hCase hLoc).eventually
      (lt_mem_nhds (show (1/4:ℝ) < 1/2 by norm_num)),
      (location_original_rank_geometry hs hCase hLoc)] with i hi hD
    have hS : (0:ℝ) < (slice (s.params i).n (s.params i).d).card := by
      rw [slice,card_powersetCard,card_univ,Fintype.card_fin]
      exact_mod_cast Nat.choose_pos (show (s.params i).d ≤ (s.params i).n from (Nat.le_add_left _ _).trans (hs.1 i).1.2.2)
    exact ((lt_div_iff₀ hS).1 hi).le

end Window.Location
