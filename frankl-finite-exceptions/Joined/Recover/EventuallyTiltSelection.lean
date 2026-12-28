module

public import Joined.Recover.GridStepChoice
public import Joined.Recover.MedianTiltSelection

@[expose] public section

open Filter Finset Classical
open scoped Topology

namespace Window.Recover

set_option maxHeartbeats 2600000 in
/-- The selection leading to the tilted count, with any prescribed
positive loss and any prescribed price tolerance. -/
theorem eventually_tilt_selection (s : Sequence) (hb : s.Base) (hd : DeviationRegime s)
    (ρ : ℕ → ℝ) (hρp : ∀ i, 0 < ρ i) (hρ : LocalWidthScale s ρ)
    {η ε s₁ : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4) (hε : 0 < ε) (hs₁ : 1 ≤ s₁) :
    ∃ H : ℕ, 1 ≤ H ∧ ∃ z : ℝ, s₁ ≤ z ∧
      ∀ᶠ i in atTop,
        let a := s.params i
        ∃ J, InLocalWindow a (ρ i) J ∧ width a J < a.n ∧
          Nonempty (TiltSelection a (s.family i) J H z ε η) := by
  obtain ⟨A,c,hA,hc,hLocal⟩ := eventually_localized_family
  have hExp : Tendsto (fun i : ℕ => A*Real.exp (-c*i)) atTop (𝓝 0) := by
    have hC : Tendsto (fun i : ℕ => c*(i : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hc
    have h := (tendsto_const_nhds (x := A)).mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp hC)
    simpa only [Function.comp_apply,neg_mul,mul_zero] using h
  obtain ⟨H,hH,hHA⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (hExp.eventually_lt_const (by positivity : 0 < η/8))).exists
  let b := 40*(H : ℝ)
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH₀ : (0 : ℝ) < H := by linarith only [hH']
  obtain ⟨κ,hκ,hCount⟩ := local_counts_rank b (by dsimp [b]; linarith only [hH'])
  obtain ⟨z,hz,hκz⟩ := ((eventually_ge_atTop (max s₁ (4*(H : ℝ)))).and
    (hκ.eventually_lt_const (by positivity : 0 < η/32))).exists
  have hz₁ : s₁ ≤ z := (le_max_left _ _).trans hz
  have hz₂ : 4*(H : ℝ) ≤ z := (le_max_right _ _).trans hz
  have hz₀ : 1 ≤ z := hs₁.trans hz₁
  let T := z+4*H
  have hT : 1 ≤ T := by dsimp [T]; linarith only [hz₀,hH']
  have hTp : 0 < T := by linarith only [hT]
  obtain ⟨ς,hς,hς',hες,hSmall⟩ := exists_small_grid_step hH₀ hTp hε
    (by positivity : 0 < η/16)
  let q := 72*(H : ℝ)/ς+4
  let Q := max (q+1) ((4*(H : ℝ)+2*ε)*(q+1)/ε+1)
  have hRbig := hb.2.1.eventually (eventually_ge_atTop ⌈Q⌉₊)
  have hVS := (width_deviation_scale s hb hd).2.1
  have hLam := (width_deviation_divergence s hb hd).1
  refine ⟨H,hH,z,hz₁,?_⟩
  filter_upwards [hLocal s ρ hb hd hρp hρ H hH (η/8) (by positivity),
    hCount s ρ hb hd hρ z hz₀ (η/32) (by positivity),
    eventually_grid_scale s hb hd ρ hρp hρ H T ς hH' hT hς hς',
    eventually_local_rank_setup s hb hd ρ hρ 1 (by norm_num),
    eventually_deviation_benchmark s hb hd ρ hρp hρ (by norm_num : (0 : ℝ) < 1/2) (by norm_num),
    hVS.eventually_lt_const (show 0 < 4*ς/ε by positivity),
    hρ.2.1.eventually (eventually_ge_atTop (18*(H : ℝ)+1)),
    hLam.eventually (eventually_ge_atTop (36*(H : ℝ))),hRbig,
    width_eventually_geometry s hb hd]
    with i hloc hcnt hgrid hsetup hBench hSmallV hScale hLamI hR hGeom
  let a := s.params i
  let D := s.family i
  let v := a.ϑ
  obtain ⟨J,hJ,hCenter,S₀,hLoc,hLoss₀⟩ := hloc
  obtain ⟨_,_,hv,hSetup⟩ := hsetup
  have hSetup := hSetup J hJ
  let R := ⌈17*(H : ℝ)*(a.r : ℝ)/v^2⌉₊
  let g := ⌊ς*(a.r : ℝ)/v^2⌋₊
  let B := ⌈T/v⌉₊
  have hg := hgrid J hJ
  change GridScale a J H T ς R g B at hg
  have hv : 0 < v := hv
  have hR₀ : R ≤ width a J := by have := hg.left_room; omega
  have hr : 0 < a.r := (by decide : 0 < 3).trans_le (hb.1 i).1.1
  have hr' : (0 : ℝ) < a.r := by exact_mod_cast hr
  have hv' := hg.tilt_small
  have hv₂ : v^2 ≤ 1 := by nlinarith only [mul_le_mul hv' hv' hv.le zero_le_one]
  have hwp : a.Valid := (hb.1 i).1
  have hn : a.n ≤ a.r*a.d := hGeom.1
  have hAdm : Admissible a D := (hb.1 i).2.2.2.2.2.1
  have hShift : Shifted D := (hb.1 i).2.2.2.2.1
  have hSlice : D ⊆ slice a.n a.d := fun X hX => mem_slice.mpr (hAdm.1 X hX)
  let High := S₀.filter (fun X => z/v < centeredAtWidth a X (width a J))
  let S := S₀ \ High
  have hP : 0 < peakAtom a := peak_atom_positive a hwp
  have hBench₀ : peakAtom a/v ≤ 4*(D.card : ℝ) := by
    apply (div_le_iff₀ hv).mpr
    change (1-1/2)*peakAtom a ≤ 2*v*D.card at hBench
    nlinarith only [hBench]
  have hDpos : 0 < (D.card : ℝ) := by
    have positive : 0 < peakAtom a/v := by positivity
    linarith only [positive.trans_le hBench₀]
  have hTail (K : ℕ) (hK : InLocalWindow a (ρ i) K) :
      (((slice a.n a.d).filter (fun X => nearbyClass a b K X ∧
        z/a.ϑ ≤ centeredAtWidth a X (width a K))).card : ℝ) ≤ η/4*D.card := by
    have h := hcnt K hK
    have hh := mul_le_mul_of_nonneg_right (show κ z+η/32 ≤ η/16 by linarith only [hκz])
      (show 0 ≤ peakAtom a/v by positivity)
    have hB := mul_le_mul_of_nonneg_left hBench₀ (show 0 ≤ η/16 by positivity)
    change _ ≤ (κ z+η/32)*peakAtom a/v at h
    refine h.trans ?_
    rw [mul_div_assoc]
    exact hh.trans (hB.trans_eq (by ring))
  have hHigh : (High.card : ℝ) ≤ η/4*D.card := by
    have hsub : High ⊆ (slice a.n a.d).filter (fun X => nearbyClass a b J X ∧
        z/a.ϑ ≤ centeredAtWidth a X (width a J)) := by
      intro X hX
      obtain ⟨hx,hz⟩ := mem_filter.mp hX
      obtain ⟨j,hj,hd,hz₀⟩ := hLoc.nearby X hx
      have hh : 13*(H : ℝ) ≤ b := by dsimp [b]; linarith only [hH₀]
      exact mem_filter.mpr ⟨hSlice (hLoc.subset hx),
        ⟨⟨j,hj,hd.trans (div_le_div_of_nonneg_right hh (sq_nonneg _)),hz₀⟩,hz.le⟩⟩
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hTail _ hJ)
  have hLossS : ((D \ S).card : ℝ) ≤ η/2*D.card := by
    have hsub : D \ S ⊆ (D \ S₀) ∪ High := by
      intro X hx
      obtain ⟨hX,hn⟩ := Finset.mem_sdiff.mp hx
      by_cases h : X ∈ S₀
      · exact mem_union_right _ (by by_contra hp; exact hn (Finset.mem_sdiff.mpr ⟨h,hp⟩))
      · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hX,h⟩)
    have hh : ((D \ S).card : ℝ) ≤ ((D \ S₀).card : ℝ)+(High.card : ℝ) :=
      by exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    have he := mul_le_mul_of_nonneg_right
      (show A*Real.exp (-c*H)+η/8 ≤ η/4 by linarith only [hHA]) hDpos.le
    exact hh.trans ((add_le_add (hLoss₀.trans he) hHigh).trans_eq (by ring))
  have hSsubset : S ⊆ D := sdiff_subset.trans hLoc.subset
  have hScard : (D.card : ℝ)/2 ≤ S.card := by
    have he := card_sdiff_add_card_eq_card hSsubset
    have he' : ((D \ S).card : ℝ)+S.card=D.card := by exact_mod_cast he
    have hh := mul_le_mul_of_nonneg_right hη' hDpos.le
    nlinarith only [hLossS,he',hh,hDpos]
  have hLocS : LocalizedAt a D S J H := ⟨hSsubset,
    fun X hX => hLoc.barrier X (sdiff_subset hX),fun X hX => hLoc.nearby X (sdiff_subset hX)⟩
  have hBound (X : Row a.n) (hX : X ∈ S) :
      |(((prefixCount (width a J) X : ℕ) : ℤ)-J)| ≤ B := by
    have hXU := hLocS.barrier X hX (width a J) hSetup.cut_lt.le
    have hXL : -(4*(H : ℝ)/v) ≤ centeredAtWidth a X (width a J) := by
      simpa only [sub_self,abs_zero,mul_zero,zero_div,zero_sub,neg_div] using hXU
    have hXR : centeredAtWidth a X (width a J) ≤ z/v := by
      obtain ⟨hX₀,hXN⟩ := Finset.mem_sdiff.mp hX
      exact le_of_not_gt (fun h => hXN (mem_filter.mpr ⟨hX₀,h⟩))
    have he : centeredAtWidth a X (width a J) = (prefixCount (width a J) X : ℝ)-J := by
      unfold centeredAtWidth
      rw [width,Nat.cast_add,Nat.cast_mul]
      field_simp [hr'.ne']
      ring
    have hh : |centeredAtWidth a X (width a J)| ≤ (B : ℝ) := by
      refine abs_le.mpr ⟨?_,?_⟩
      · have h := div_le_div_of_nonneg_right (show 4*(H : ℝ) ≤ T by
          dsimp [T]; linarith only [hz₀]) hv.le
        linarith only [hXL,hg.rank_lower,h]
      · exact hXR.trans ((div_le_div_of_nonneg_right (show z ≤ T by dsimp [T]; linarith only [hH₀])
          hv.le).trans hg.rank_lower)
    rw [he] at hh
    exact_mod_cast hh
  have hQ : Q ≤ (a.r : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hR)
  have hCard₀ : q+1 ≤ (a.r : ℝ) := (le_max_left _ _).trans hQ
  have hCard : (4*(H : ℝ)+2*ε)*(q+1) < (a.r : ℝ)*ε := by
    have he := (le_max_right _ _).trans hQ
    have hp := mul_le_mul_of_nonneg_right he hε.le
    have hh : ((4*(H : ℝ)+2*ε)*(q+1)/ε+1)*ε=(4*H+2*ε)*(q+1)+ε := by
      field_simp [hε.ne']
    rw [hh] at hp
    linarith only [hp,hε]
  have hCoef : 2*(B : ℝ)+1 ≤ (2*T+3)/v := by
    apply (le_div_iff₀ hv).mpr
    nlinarith only [hg.rank_upper,hv']
  have hExp : Real.exp (3*v*B) ≤ Real.exp (3*(T+1)) := Real.exp_le_exp.mpr
    (by linarith only [hg.rank_upper])
  let P := 2*Real.exp (-(ε^2/(1728*ς)))
  let L := q*(2*(B : ℝ)+1)*peakAtom a*Real.exp (3*v*B)*P
  have hL : L ≤ η/4*D.card := by
    have hQp : 0 ≤ q := by dsimp [q]; positivity
    have hh := mul_le_mul
      (mul_le_mul_of_nonneg_left hCoef hQp) hExp
      (Real.exp_pos _).le (by positivity)
    have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ peakAtom a*P by positivity)
    have hC : 0 ≤ q*(2*T+3)*Real.exp (3*(T+1))*P := by positivity
    have h₁ := mul_le_mul_of_nonneg_left hBench₀ hC
    have h₂ := mul_le_mul_of_nonneg_right hSmall.le (show 0 ≤ 4*(D.card : ℝ) by positivity)
    change q*(2*T+3)*Real.exp (3*(T+1))*P*(4*(D.card : ℝ)) ≤
      (η/16)*(4*(D.card : ℝ)) at h₂
    change q*(2*(B : ℝ)+1)*peakAtom a*Real.exp (3*v*B)*P ≤ η/4*D.card
    ring_nf at hh' h₁ h₂ ⊢
    linarith only [hh',h₁,h₂]
  have hLS : L < (S.card : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hη' hDpos.le
    have h : η/4*(D.card : ℝ) < (D.card : ℝ)/2 := by nlinarith only [hh,hDpos]
    exact hL.trans_lt (h.trans_le hScard)
  have hεv : ε*a.ϑ ≤ 4*ς := by
    have h := (lt_div_iff₀ hε).mp hSmallV
    nlinarith only [h]
  have hCard₀' : 72*(H : ℝ)/ς+5 ≤ (a.r : ℝ) := by
    convert hCard₀ using 1 <;> dsimp [q] <;> ring
  have hCard' : (4*(H : ℝ)+2*ε)*(72*(H : ℝ)/ς+5) < (a.r : ℝ)*ε := by
    convert hCard using 1 <;> dsimp [q] <;> ring
  obtain ⟨F,hFS,hLossF,G,p,hPrice⟩ := price_local_grid hH' hT hς hε hες hεv hwp hr
    hShift hAdm hJ.1 hSetup hg hLocS hBound hCard₀' hCard' hLS
  have hFsubset : F ⊆ D := hFS.trans hSsubset
  have hLossD : ((D \ F).card : ℝ) ≤ (3*η/4)*D.card := by
    have hsub : D \ F ⊆ (D \ S) ∪ (S \ F) := by
      intro X hx
      obtain ⟨hXD,hXF⟩ := Finset.mem_sdiff.mp hx
      by_cases hXS : X ∈ S
      · exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨hXS,hXF⟩)
      · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hXD,hXS⟩)
    have hh : ((D \ F).card : ℝ) ≤ ((D \ S).card : ℝ)+((S \ F).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    exact hh.trans ((add_le_add hLossS (hLossF.trans hL)).trans_eq (by ring))
  have hRpos : 0 < R := by
    exact_mod_cast (lt_of_lt_of_le (show 0 < 17*(H : ℝ)*(a.r : ℝ)/v^2 by positivity) hg.radius_lower)
  have hRn : width a J+R < a.n := by
    have hP := hg.right_room
    have hn := hSetup.cut_lt.le
    omega
  have hLamI' : 36*(H : ℝ) ≤ v^2*a.W := by
    have he : v^2*a.W=a.lam*v := by change v^2*(a.lam/v)=_; field_simp [hv.ne']
    exact he.symm ▸ hLamI
  have hRt : a.t+R ≤ width a J := by
    have hBound : (R : ℝ) ≤ (a.r : ℝ)*J := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hv)
      have h := (le_div_iff₀ (sq_pos_of_pos hv)).mp hg.radius_upper
      have h' := mul_le_mul_of_nonneg_right hLamI' hr'.le
      have h'' := mul_le_mul_of_nonneg_right hSetup.inside_large (show 0 ≤ v^2*a.r by positivity)
      nlinarith only [h,h',h'']
    have h : R ≤ a.r*J := by exact_mod_cast hBound
    exact Nat.add_le_add_left h _
  have hScale' : (R : ℝ)+a.r ≤ ρ i*a.w := by
    have h : 18*(H : ℝ)+1 ≤ ρ i*(v^2*a.W) := by
      have he : ρ i*(v^2*a.W)=ρ i*v*a.lam := by
        change ρ i*(v^2*(a.lam/v))=_
        field_simp [hv.ne']
      exact he.symm ▸ hScale
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hv)
    have hh := (le_div_iff₀ (sq_pos_of_pos hv)).mp hg.radius_upper
    have h' := mul_le_mul_of_nonneg_right h hr'.le
    have h'' := mul_le_mul_of_nonneg_left hv₂ hr'.le
    change ((R : ℝ)+a.r)*v^2 ≤ ρ i*((a.r : ℝ)*a.W)*v^2
    nlinarith only [hh,h',h'']
  obtain ⟨K,hKw,hKn,hSelected⟩ := median_tilt_selection hwp hr hv hv' hn hH' hg.radius_upper
    hR₀ hRt hRn hCenter hScale' hLoc (hFS.trans sdiff_subset) hLossD G p hPrice hTail hSlice
  convert (show ∃ K, InLocalWindow a (ρ i) K ∧ width a K < a.n ∧
      Nonempty (TiltSelection a D K H z ε (3*η/4+η/4)) from ⟨K,hKw,hKn,hSelected⟩) using 1
  rw [show 3*η/4+η/4=η by ring]

end Window.Recover
