module

public import Joined.Location.AuxiliaryScoreAlignment
public import Joined.Location.LocationAuxiliaryKernel
public import Joined.Location.LocationSubpower

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

noncomputable def precisionPartVariance {L : ℕ} (m : ℕ) (r : ℝ) (v : Fin L → ℝ) : ℝ :=
  let I := initialSegment L m
  let J := Iᶜ
  ((∑ x ∈ I,(v x-partMean I v)^2)+(∑ x ∈ J,(v x-partMean J v)^2))/r

noncomputable def precisionPartSlope {L : ℕ} (m : ℕ) (v : Fin L → ℝ) : ℝ :=
  let I := initialSegment L m
  partMean Iᶜ v-partMean I v

theorem precision_part_variance_nonneg {L : ℕ} (m : ℕ) (r : ℝ) (v : Fin L → ℝ) (hr : 0 ≤ r) :
    0 ≤ precisionPartVariance m r v := by unfold precisionPartVariance; positivity

/-- The part means of a nondecreasing score are ordered. -/
theorem precision_part_slope_nonneg {L m : ℕ} (hm : 0 < m) (hmL : m < L)
    (v : Fin L → ℝ) (hv : Monotone v) : 0 ≤ precisionPartSlope m v := by
  let I := initialSegment L m
  let J := Iᶜ
  have hI : (0:ℝ) < I.card := by unfold I; rw [card_initialSegment hmL.le]; exact_mod_cast hm
  have hJ : (0:ℝ) < J.card := by
    unfold J I
    rw [card_compl,Fintype.card_fin,card_initialSegment hmL.le]
    exact_mod_cast Nat.sub_pos_of_lt hmL
  have hPoint (x : Fin L) (hx : x ∈ I) (y : Fin L) (hy : y ∈ J) : v x ≤ v y := by
    have hx' := mem_initialSegment.mp hx
    have hy' := le_of_not_gt (fun h => mem_compl.mp hy (mem_initialSegment.mpr h))
    exact hv (hx'.le.trans hy')
  unfold precisionPartSlope partMean
  change 0 ≤ (∑ x ∈ J,v x)/(J.card:ℝ)-(∑ x ∈ I,v x)/(I.card:ℝ)
  apply sub_nonneg.mpr
  apply (div_le_div_iff₀ hI hJ).2
  calc
    _ = ∑ x ∈ I,∑ _ ∈ J,v x := by simp only [sum_const,nsmul_eq_mul,mul_comm,← sum_mul]
    _ ≤ ∑ x ∈ I,∑ y ∈ J,v y := sum_le_sum fun x hx => sum_le_sum fun y hy => hPoint x hx y hy
    _ = _ := by rw [sum_comm]; simp only [sum_const,nsmul_eq_mul,mul_comm,← sum_mul]

/-- Discarding the constant on each side of the cut leaves no more
energy than subtracting any normalized prefix at the same cut. -/
theorem precision_part_variance_le_prefix {L m : ℕ} (r : ℝ) (hr : 0 < r)
    (v : Fin L → ℝ) :
    precisionPartVariance m r v ≤ (∑ x,(v x-normalizedNegativePrefix L m r x)^2)/r := by
  let I := initialSegment L m
  let J := Iᶜ
  let E := normalizedNegativePrefix L m r
  let c := -(√r/√((m:ℝ)*(1-(m:ℝ)/L)))
  have hI (x : Fin L) (hx : x ∈ I) : E x = c*(1-(m:ℝ)/L) := by
    unfold E normalizedNegativePrefix prefixCoeff c
    rw [ite_eq_left (mem_initialSegment.mp hx)]
  have hJ (x : Fin L) (hx : x ∈ J) : E x = c*(0-(m:ℝ)/L) := by
    unfold E normalizedNegativePrefix prefixCoeff c
    rw [ite_eq_right (fun h => mem_compl.mp hx (mem_initialSegment.mpr h))]
  unfold precisionPartVariance
  apply div_le_div_of_nonneg_right _ hr.le
  rw [← sum_add_sum_compl I (fun x => (v x-E x)^2)]
  change _ ≤ (∑ x ∈ I,(v x-E x)^2)+(∑ x ∈ J,(v x-E x)^2)
  refine add_le_add ?_ ?_
  · rw [sum_congr rfl (fun x hx => congrArg (fun a : ℝ => (v x-a)^2) (hI x hx)),
      part_variance_decomposition I v (c*(1-(m:ℝ)/L))]
    exact le_add_of_nonneg_right (by positivity)
  · rw [sum_congr rfl (fun x hx => congrArg (fun a : ℝ => (v x-a)^2) (hJ x hx)),
      part_variance_decomposition J v (c*(0-(m:ℝ)/L))]
    exact le_add_of_nonneg_right (by positivity)

/-- Unit energy splits exactly into within-part variance and the
one-dimensional prefix direction. -/
theorem precision_part_unit_energy {L m : ℕ} (hm : 0 < m) (hmL : m < L)
    (r : ℝ) (hr : 0 < r) (v : Fin L → ℝ)
    (hv : ∑ x,v x = 0) (hE : ∑ x,(v x)^2 = r) :
    1 = precisionPartVariance m r v+((m:ℝ)/r*(1-(m:ℝ)/L))*(precisionPartSlope m v)^2 := by
  have h := part_mean_gap_energy hm hmL v hv
  rw [hE] at h
  unfold precisionPartVariance precisionPartSlope
  dsimp only at h ⊢
  field_simp
  convert h using 1 <;> ring

/-- The auxiliary cut removes only a vanishing fraction of the
canonical prefix. -/
theorem location_auxiliary_prefix_ratio {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000) :
    let m i := width (s.params i) (K i)
    let m' i := width (auxiliaryParameters (s.params i) (locationEndSteps (s.params i) ε)) (K i)
    Tendsto (fun i => (m' i:ℝ)/(m i:ℝ)) atTop (𝓝 1) := by
  intro m m'
  let h i := locationEndSteps (s.params i) ε
  let P i := (Split.pure (s.params i) (K i)).P
  have hP : Tendsto P atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (location_rank_tendsto hs hCase hLoc))
  have hLam := location_lambda_div_root_rank hs hCase hLoc
  have hLK : Tendsto (fun i => (s.params i).lam/(K i:ℝ)) atTop (𝓝 0) := by
    have h := hLam.mul (tendsto_inv_atTop_zero.comp hP)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hP.eventually_gt_atTop 0] with i hi
    have hp : 0 < P i := hi
    have he : (P i)^2 = (K i:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    change (s.params i).lam/P i*(P i)⁻¹ = _
    rw [← he]
    ring
  have hRatio : Tendsto (fun i => (h i:ℝ)/(m i:ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ hLK
    filter_upwards [location_end_step_properties hs hCase ε hε hε₁,
      (location_rank_tendsto hs hCase hLoc).eventually_gt_atTop 0] with i hi hk
    let a := s.params i
    have hr : (0:ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
    have hk' : (0:ℝ) < K i := by exact_mod_cast hk
    have hm : (a.r:ℝ)*K i ≤ m i := by
      exact_mod_cast (show a.r*K i ≤ m i from Nat.le_add_left _ _)
    have hT : (h i:ℝ) ≤ a.t := by exact_mod_cast hi.1
    refine (div_le_div_of_nonneg_right hT (Nat.cast_nonneg _)).trans ?_
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hr hk') hm).trans_eq (by
      unfold Parameters.lam
      ring)
  have hlim := (tendsto_const_nhds (x := (1:ℝ)) (f := atTop)).sub hRatio
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [location_end_step_properties hs hCase ε hε hε₁] with i hi
  let a := s.params i
  have hm : 0 < m i := (zero_lt_one.trans_le (hs.1 i).1.2.1).trans_le (Nat.le_add_right _ _)
  have hh : h i ≤ m i := hi.1.trans (Nat.le_add_right _ _)
  have he : m' i = m i-h i := auxiliary_width_eq a (K i) (h i) hi.1
  rw [he,Nat.cast_sub hh,sub_div,div_self (by exact_mod_cast hm.ne')]

/-- The aligned score has vanishing within-part energy on the
auxiliary cut. Its slope there is comparable to one over the rank scale. -/
theorem precision_auxiliary_slope_and_variance {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000)
    (v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ)
    (hV : ∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x,v i x) = 0 ∧ (∑ x,(v i x)^2) = (s.params i).r)
    (hFit : Tendsto (fun i => let a := s.params i
      (∑ x,(v i x-normalizedNegativePrefix (a.r*a.d) (width a (K i)) a.r x)^2)/(a.r:ℝ))
      atTop (𝓝 0)) :
    let m i := width (auxiliaryParameters (s.params i) (locationEndSteps (s.params i) ε)) (K i)
    let P i := (Split.pure (s.params i) (K i)).P
    Tendsto (fun i => precisionPartVariance (m i) (s.params i).r (v i)) atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, (1/2:ℝ)/P i ≤ precisionPartSlope (m i) (v i) ∧
      precisionPartSlope (m i) (v i) ≤ 2/P i := by
  intro m P
  let n i := width (s.params i) (K i)
  let W i := precisionPartVariance (m i) (s.params i).r (v i)
  let h i := locationEndSteps (s.params i) ε
  have hH := location_end_step_properties hs hCase ε hε hε₁
  have hGeom : ∀ᶠ i in atTop, let a := s.params i; let L := a.r*a.d
      0 < m i ∧ m i ≤ n i ∧ n i < L ∧ (n i:ℝ) ≤ 3*L/4 ∧
      (K i:ℝ) ≤ (m i:ℝ)/a.r ∧ (m i:ℝ)/a.r ≤ 2*(K i:ℝ) := by
    filter_upwards [hH,location_original_rank_geometry hs hCase hLoc,
      location_prefix_mean hs hCase hLoc,(location_rank_tendsto hs hCase hLoc).eventually_ge_atTop 2] with
      i hh hg hm hK
    intro a L
    have hn : a.n ≤ L := by exact_mod_cast sub_nonneg.mp (hs.1 i).2.2.1
    have hn' : (a.n:ℝ) ≤ L := by exact_mod_cast hn
    have hM : (n i:ℝ) ≤ 3*a.n/4 := hm.1
    have hr : 0 < a.r := (by decide : 0 < 3).trans_le (hs.1 i).1.1
    have hd : 0 < a.d := hg.1
    have he : m i = n i-h i := auxiliary_width_eq a (K i) (h i) hh.1
    have hKm : (m i:ℝ)/a.r = (K i:ℝ)+((a.t-h i:ℕ):ℝ)/a.r := by
      have he := auxiliary_prefix_mean a (K i) (h i) hr hd
      rw [auxiliary_rate a (h i) hd,one_div_mul_eq_div] at he
      exact he
    have hK' : (2:ℝ) ≤ K i := by exact_mod_cast hK
    have hML : (K i:ℝ) ≤ (m i:ℝ)/a.r := hKm.symm ▸ le_add_of_nonneg_right (by positivity)
    have hM' : 0 < m i := by
      by_contra! hn
      have hz : m i = 0 := by omega
      rw [hz,Nat.cast_zero,zero_div] at hML
      linarith only [hML,hK']
    have hR : ((a.t-h i:ℕ):ℝ)/a.r ≤ 2 := hh.2.trans (by linarith only [hε₁])
    exact ⟨hM',he.trans_le (Nat.sub_le _ _),hg.2.2.2.1.trans_le hn,by linarith only [hM,hn'],
      hML,by linarith only [hKm,hR,hK']⟩
  have hDist : Tendsto (fun i => let a := s.params i
      (∑ x,(normalizedNegativePrefix (a.r*a.d) (m i) a.r x-
        normalizedNegativePrefix (a.r*a.d) (n i) a.r x)^2)/(a.r:ℝ)) atTop (𝓝 0) := by
    have hRatio := location_auxiliary_prefix_ratio hs hCase hLoc ε hε hε₁
    have hLim := ((hRatio.sub (tendsto_const_nhds (x := (1:ℝ)) (f := atTop))).abs).const_mul 8
    rw [sub_self,abs_zero,mul_zero] at hLim
    refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ hLim
    filter_upwards [hGeom] with i hi
    have hr : (0:ℝ) < (s.params i).r := by exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
    exact negative_prefix_distance_of_ratio hi.1 (hi.1.trans_le hi.2.1) (hi.2.1.trans_lt hi.2.2.1)
      hi.2.2.1 hi.2.2.2.1 _ hr
  have hW : Tendsto W atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => by unfold W precisionPartVariance; positivity) ?_
      (by simpa only [add_zero,mul_zero] using (hFit.add hDist).const_mul 2)
    filter_upwards [hGeom] with i h
    let a := s.params i
    let L := a.r*a.d
    let x := normalizedNegativePrefix L (m i) a.r
    let y := normalizedNegativePrefix L (n i) a.r
    have hr : (0:ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
    have he (j : Fin L) : (v i j-x j)^2 ≤ 2*((v i j-y j)^2+(x j-y j)^2) := by
      nlinarith only [sq_nonneg ((v i j-y j)+(x j-y j))]
    have hSum := div_le_div_of_nonneg_right (sum_le_sum (s := (univ : Finset (Fin L))) fun j _ => he j) hr.le
    change W i ≤ 2*((∑ j,(v i j-y j)^2)/(a.r:ℝ)+(∑ j,(x j-y j)^2)/(a.r:ℝ))
    refine (precision_part_variance_le_prefix a.r hr (v i)).trans (hSum.trans_eq ?_)
    simp only [← mul_sum,sum_add_distrib]
    ring
  refine ⟨hW,?_⟩
  filter_upwards [hW.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),hGeom,hV,
    (location_rank_tendsto hs hCase hLoc).eventually_gt_atTop 0] with i hW h hV hk
  let a := s.params i
  let L := a.r*a.d
  let D := precisionPartSlope (m i) (v i)
  let B := (m i:ℝ)/a.r*(1-(m i:ℝ)/L)
  have hL := h.2.1.trans_lt h.2.2.1
  have hp : 0 < P i := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hP2 : (P i)^2 = (K i:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hr : (0:ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
  have hL' : (0:ℝ) < L := by exact_mod_cast h.1.trans hL
  have hD : 0 ≤ D := precision_part_slope_nonneg h.1 hL (v i) hV.1
  have hB₀ : (K i:ℝ)/4 ≤ B := by
    have hm : (m i:ℝ) ≤ n i := by exact_mod_cast h.2.1
    have hQ : (m i:ℝ)/L ≤ 3/4 := (div_le_iff₀ hL').2 (by linarith only [hm,h.2.2.2.1])
    exact (show (K i:ℝ)/4 = (K i:ℝ)*(1/4) by ring).le.trans
      (mul_le_mul h.2.2.2.2.1 (by linarith only [hQ]) (by norm_num) (by positivity))
  have hB₁ : B ≤ 2*(K i:ℝ) := (mul_le_of_le_one_right
    (by positivity : 0 ≤ (m i:ℝ)/a.r) (by linarith only [show 0 ≤ (m i:ℝ)/(L:ℝ) by positivity])).trans h.2.2.2.2.2
  have hEn : 1 = W i+B*D^2 := precision_part_unit_energy h.1 hL _ hr (v i) hV.2.1 hV.2.2
  have hW₀ : 0 ≤ W i := precision_part_variance_nonneg _ _ _ hr.le
  have hW₁ : W i < 1/2 := hW
  have hpD : 0 ≤ P i*D := mul_nonneg hp.le hD
  have hLower : (1/2:ℝ) ≤ P i*D := by
    apply (sq_le_sq₀ (by norm_num) hpD).1
    rw [mul_pow,hP2]
    nlinarith only [hEn,hW₁,mul_le_mul_of_nonneg_right hB₁ (sq_nonneg D)]
  have hUpper : P i*D ≤ 2 := by
    apply (sq_le_sq₀ hpD (by norm_num)).1
    rw [mul_pow,hP2]
    nlinarith only [hEn,hW₀,mul_le_mul_of_nonneg_right hB₀ (sq_nonneg D)]
  exact ⟨(div_le_iff₀ hp).2 (by linarith only [hLower]),(le_div_iff₀ hp).2 (by linarith only [hUpper])⟩

end Window.Location
