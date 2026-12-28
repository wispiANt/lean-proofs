module

public import Joined.Recover.DeviationFinish
public import Joined.Recover.EventuallyTiltSelection
public import Joined.Recover.TiltSaturation
public import Joined.Recover.TiltSelectionCount
public import Joined.Recover.TiltSelectionExtra

@[expose] public section

open Filter Finset Classical
open scoped Topology

namespace Window.Recover

set_option maxHeartbeats 3000000 in
/-- Assemble the final quantitative choices in G2 for a fixed tolerance. -/
theorem eventually_deviation_final_tolerance (s : Sequence) (hb : s.Base)
    (hd : DeviationRegime s) (ρ : ℕ → ℝ) (hρp : ∀ i, 0 < ρ i) (hρ : LocalWidthScale s ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ J : ℕ,
      J ≤ (s.params i).d ∧ width (s.params i) J < (s.params i).n ∧
      |(width (s.params i) J : ℝ)/(s.params i).w-1| ≤ ε ∧
      (((s.family i) \ block (s.params i) J).card : ℝ) ≤ ε*(s.family i).card := by
  let χ := min (ε/32) (1/16 : ℝ)
  have hχ : 0 < χ := lt_min (by positivity) (by norm_num)
  have hχε : χ ≤ ε/32 := min_le_left _ _
  let B := max 1 ((1-Real.log χ)/5)
  have hB : 1 ≤ B := le_max_left _ _
  have hBp : 0 < B := by linarith only [hB]
  have hFar : Real.exp (1-5*B) ≤ χ := by
    rw [← Real.exp_log hχ]
    exact Real.exp_le_exp.mpr (by linarith only [le_max_right 1 ((1-Real.log χ)/5)])
  let δ := χ/(4*Real.exp (3*B))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let p := χ/(2*B*Real.exp (3*B))
  have hp : 0 < p := by dsimp [p]; positivity
  let Λ := max 1 (2*(-Real.log p)/δ)
  have hΛ : 0 < Λ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hProba : Real.exp (-(Λ*δ/2)) ≤ p := by
    rw [← Real.exp_log hp]
    apply Real.exp_le_exp.mpr
    have hh := (div_le_iff₀ hδ).mp (le_max_right 1 (2*(-Real.log p)/δ))
    linarith only [hh]
  let q₀ := min (1/512 : ℝ) (δ/(4*Λ))
  have hq₀ : 0 < q₀ := lt_min (by norm_num) (by positivity)
  have hq₁ : q₀ ≤ 1/512 := min_le_left _ _
  have hqδ : q₀ ≤ δ/(4*Λ) := min_le_right _ _
  let η := min χ (min (1/40 : ℝ) (q₀/128))
  have hη : 0 < η := lt_min hχ (lt_min (by norm_num) (by positivity))
  have hηχ : η ≤ χ := min_le_left _ _
  have hη₁ : η ≤ 1/40 := (min_le_right _ _).trans (min_le_left _ _)
  have hηq : η ≤ q₀/128 := (min_le_right _ _).trans (min_le_right _ _)
  let e := min (η/18) (min (δ/3) (B/6))
  have he : 0 < e := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have heη : e ≤ η/18 := min_le_left _ _
  have heδ : e ≤ δ/3 := (min_le_right _ _).trans (min_le_left _ _)
  have heB : e ≤ B/6 := (min_le_right _ _).trans (min_le_right _ _)
  let s₀ := max B (max 1 (-Real.log η))
  have hs₀ : 1 ≤ s₀ := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨H,hH,z,hz,hSelected⟩ := eventually_tilt_selection s hb hd ρ hρp hρ
    hη (by linarith only [hη₁]) he hs₀
  have hzB : B ≤ z := (le_max_left _ _).trans hz
  have hz₀ : 0 ≤ z := by linarith only [hz,hs₀]
  have hTail : Real.exp (-z) ≤ η := by
    rw [← Real.exp_log hη]
    have hh : -Real.log η ≤ z := ((le_max_right _ _).trans (le_max_right _ _)).trans hz
    exact Real.exp_le_exp.mpr (by linarith only [hh])
  let ζ := min η (χ/(z+1))
  have hζ : 0 < ζ := lt_min hη (by positivity)
  have hζη : ζ ≤ η := min_le_left _ _
  have hζχ : ζ ≤ χ/(z+1) := min_le_right _ _
  let C := ((80*(H : ℝ)*z/e)*Real.exp (3*z))/ζ
  have hLam := (width_deviation_divergence s hb hd).1
  have hV := (width_deviation_scale s hb hd).2.1
  have hGeom := width_eventually_geometry s hb hd
  filter_upwards [hSelected,
    eventually_local_rank_setup s hb hd ρ hρ 1 (by norm_num),
    eventually_tilt_profile_penalty s hb hd ρ hρp hρ,
    eventually_rank_denominator_lower s hb hd ρ hρp hρ hη,
    eventually_deviation_benchmark s hb hd ρ hρp hρ hη (by linarith only [hη₁]),
    hρ.1.eventually_lt_const (show 0 < min (1/16 : ℝ) (ε/3) by positivity),
    hV.eventually_lt_const (show 0 < min (1/16 : ℝ) (min (1/Λ) (η/2)) by positivity),
    hb.2.1.eventually (eventually_ge_atTop 16),hLam.eventually (eventually_ge_atTop C),hGeom]
    with i hSel hSetup hPenalty hDen hBenchmark hρi hvi hr hBig hGeom
  let a := s.params i
  let D := s.family i
  let v := a.ϑ
  obtain ⟨J,hJ,hJn,⟨sel⟩⟩ := hSel
  let b := Split.pure a J
  let L := centeredRankSlope b
  let F := sel.family
  let q := v^2*sel.volume/(a.r : ℝ)
  let E := (80*(H : ℝ)*z/e)/(v^2*a.W)
  obtain ⟨_,_,hv,hSetup⟩ := hSetup
  have hSetup := hSetup J hJ
  change 0 < v at hv
  change v < min (1/16 : ℝ) (min (1/Λ) (η/2)) at hvi
  change 16 ≤ a.r at hr
  have hR : 0 < a.r := by omega
  have hr' : (0 : ℝ) < a.r := by exact_mod_cast hR
  have hr₁₆ : (16 : ℝ) ≤ a.r := by exact_mod_cast hr
  have hv₁₆ : v ≤ 1/16 := hvi.le.trans (min_le_left _ _)
  have hv₀ : v ≤ 1 := by linarith only [hv₁₆]
  have hvη : v ≤ η/2 := hvi.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hvΛ : Λ*v ≤ 1 := by
    have h := (le_div_iff₀ hΛ).mp (hvi.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith only [h]
  obtain ⟨ha,_,hu,_,_,hAdm,_⟩ := hb.1 i
  have hSlice : D ⊆ slice a.n a.d := fun X hX => mem_slice.mpr (hAdm.1 X hX)
  have hW : 0 < a.W := by
    have hJ₀ := hSetup.inside_large
    have hLam₀ : 0 < a.lam := by
      rw [Parameters.lam]
      exact div_pos (by exact_mod_cast ha.2.1) hr'
    exact div_pos hLam₀ hv
  have hw : 0 < a.w := by change 0 < (a.r : ℝ)*a.W; positivity
  have hNear : |(width a J : ℝ)-a.w| ≤ 3*ρ i*a.w := by
    change |(width (s.params i) J : ℝ)-(s.params i).w| ≤ 3*ρ i*(s.params i).w
    simpa only [Nat.cast_ofNat] using hJ.2
  have hρ₁ : ρ i ≤ 1/16 := hρi.le.trans (min_le_left _ _)
  have hρ₂ : ρ i ≤ ε/3 := hρi.le.trans (min_le_right _ _)
  have hM : (a.r : ℝ)*a.W/2 ≤ width a J := by
    change a.w/2 ≤ (width a J : ℝ)
    have h := mul_le_mul_of_nonneg_right hρ₁ hw.le
    nlinarith only [h,(abs_le.mp hNear).1,hw]
  have hN : (a.r : ℝ)*a.W/2 ≤ (a.n-width a J : ℕ) := by
    change a.w/2 ≤ ((a.n-width a J : ℕ) : ℝ)
    have h := mul_le_mul_of_nonneg_right hρ₁ hw.le
    have hN := hGeom.2.2.2.1
    change a.w ≤ (a.n : ℝ)/2 at hN
    rw [Nat.cast_sub hJn.le]
    nlinarith only [h,(abs_le.mp hNear).2,hN,hw]
  have ⟨_,_,hα,hβ,_,_⟩ := local_width_geometry a ha hu
    (hSetup.inside_pos.trans_le hSetup.inside_le) J hSetup.inside_le (ρ i) (hρp i).le
    (by linarith only [hρ₁]) hNear
  have hα₀ : 0 ≤ b.α := (by positivity : 0 ≤ 3*v/4).trans hSetup.α_lower
  have hβ₀ : 0 ≤ b.β := (by positivity : 0 ≤ 3*v/4).trans hSetup.β_lower
  have hα₁ : b.α ≤ 1 := by
    have h : b.α/v ≤ 2 := by linarith only [(abs_le.mp hα).2,hρ₁]
    linarith only [(div_le_iff₀ hv).mp h,hv₁₆]
  have hβ₁ : b.β ≤ 1 := by
    have h : b.β/v ≤ 2 := by linarith only [(abs_le.mp hβ).2,hρ₁]
    linarith only [(div_le_iff₀ hv).mp h,hv₁₆]
  have hB' : C ≤ v^2*a.W := by
    have h : v^2*a.W=a.lam*v := by change v^2*(a.lam/v)=_; field_simp [hv.ne']
    exact h.symm ▸ hBig
  have hSmallE : E*Real.exp (3*z) ≤ ζ := by
    have h := mul_le_mul_of_nonneg_right hB' hζ.le
    have he : C*ζ=(80*(H : ℝ)*z/e)*Real.exp (3*z) := by
      unfold C
      field_simp [hζ.ne']
    rw [he] at h
    unfold E
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < v^2*a.W by positivity)).mpr
    rw [mul_comm ζ]
    exact h
  have hD := hDen J hJ
  change (2-η)*v ≤ 1-Real.exp (-L) at hD
  have hDpos : 0 < 1-Real.exp (-L) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hv.trans_le hSetup.slope_lower)))
  have hBk : (1-η)*peakAtom a ≤ 2*v*(D.card : ℝ) := hBenchmark
  have hPk : 0 < peakAtom a := peak_atom_positive a ha
  have hD₀ : (0 : ℝ) < D.card := by
    have h := mul_pos (show 0 < 1-η by linarith only [hη₁]) hPk
    by_contra! hh
    have hneg := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*v by positivity) hh
    exact h.not_ge (hBk.trans hneg)
  have hBench₀ : peakAtom a/v ≤ 4*D.card := by
    apply (div_le_iff₀ hv).mpr
    have hh := mul_le_mul_of_nonneg_right (show (1/2 : ℝ) ≤ 1-η by linarith only [hη₁]) hPk.le
    nlinarith only [hBk,hh]
  have hLoss := sel.loss
  have hRet : (1-η)*(D.card : ℝ) ≤ F.card := by
    have he : ((D \ F).card : ℝ)+F.card = D.card := by
      exact_mod_cast card_sdiff_add_card_eq_card sel.subset
    nlinarith only [hLoss,he]
  have ⟨hC₁,hC₂,hE₁,hE₂⟩ := hPenalty J hJ
  have hMom := tilt_selection_penalty (a := a) (D := D) sel hSetup hR hC₁ hC₂ hE₁ hE₂
  change expectation (b.rank 0) (fun X => Real.exp (-L*sel.noise X)) ≤
    Real.exp ((3/4 : ℝ)*v^2-(3/8 : ℝ)*v^2*sel.volume/(a.r : ℝ)) at hMom
  rw [show (3/8 : ℝ)*v^2*sel.volume/(a.r : ℝ)=(3/8 : ℝ)*q by dsimp [q]; ring] at hMom
  have hc := tilt_selection_count (a := a) (D := D) ha hR hv hW hz₀ (show 0 ≤ (H : ℝ) by positivity) he hM hN hSetup hSlice sel
  change (F.card : ℝ) ≤ pureAtom a J/(1-Real.exp (-L))*
    (Real.exp (-z)+Real.exp (3*e/v*L)*expectation (b.rank 0)
      (fun X => Real.exp (-L*sel.noise X))+E*Real.exp (L*(z/v))) at hc
  have hExpP : Real.exp (3*e/v*L)*expectation (b.rank 0)
      (fun X => Real.exp (-L*sel.noise X)) ≤ Real.exp η*Real.exp (-(3/8 : ℝ)*q) := by
    refine (mul_le_mul_of_nonneg_left hMom (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hl : L ≤ 3*v := hSetup.slope_upper
    have hh := mul_le_mul_of_nonneg_left hl (show 0 ≤ 3*e/v by positivity)
    have hEq : 3*e/v*(3*v)=9*e := by field_simp [hv.ne'] <;> ring
    rw [hEq] at hh
    have hvsq := mul_le_mul_of_nonneg_left hv₀ hv.le
    nlinarith only [hh,hvsq,hvη,heη]
  have hExpE : E*Real.exp (L*(z/v)) ≤ η := by
    have h : L*(z/v) ≤ 3*z := by
      have hh := mul_le_mul_of_nonneg_right hSetup.slope_upper (show 0 ≤ z/v by positivity)
      refine hh.trans_eq ?_
      change 3*v*(z/v)=3*z
      field_simp [hv.ne']
    exact ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (by dsimp [E]; positivity)).trans
      hSmallE).trans hζη
  have hExpN := add_le_add (add_le_add hTail hExpP) hExpE
  have hPk' := div_le_div_of_nonneg_right (peak_atom_dominates a hJ.1) hDpos.le
  have hc' : (F.card : ℝ) ≤ peakAtom a/(1-Real.exp (-L))*
        (η+Real.exp η*Real.exp (-(3/8 : ℝ)*q)+η) := by
    refine hc.trans (mul_le_mul hPk' hExpN ?_ (by positivity))
    have hMean : 0 ≤ expectation (b.rank 0) (fun X => Real.exp (-L*sel.noise X)) :=
      div_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le) (Nat.cast_nonneg _)
    exact add_nonneg (add_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le hMean))
      (mul_nonneg (by dsimp [E]; positivity) (Real.exp_pos _).le)
  have hq₀' : 0 ≤ q := div_nonneg (mul_nonneg (sq_nonneg v) sel.volume_nonneg) hr'.le
  have hq := tilt_saturation hη.le hη₁ hv hD₀.le (Nat.cast_nonneg _) hPk hDpos hq₀' hBk hRet hD hc'
  have hq' : q ≤ q₀ := by linarith only [hq,hηq]
  have hΛQ : 2*Λ^2*q₀ ≤ Λ*δ/2 := by
    have h := (le_div_iff₀ (show 0 < 4*Λ by positivity)).mp hqδ
    have hh := mul_le_mul_of_nonneg_right h hΛ.le
    nlinarith only [hh]
  have hProb : Real.exp (2*Λ^2*q₀-Λ*δ) ≤ p :=
    (Real.exp_le_exp.mpr (by linarith only [hΛQ])).trans hProba
  have hEx := tilt_selection_extra (a := a) (D := D) ha hR hv hW hz₀ (show 0 ≤ (H : ℝ) by positivity) he
    hM hN hSetup hSlice sel ⟨hα₀,hα₁,hβ₀,hβ₁⟩ hBp.le hδ.le hΛ.le hvΛ
    (by linarith only [hv₁₆]) (by linarith only [heB]) hq'
    (by linarith only [hq₁])
  have hProduct : Real.exp (3*B)*(3*e+δ+B*Real.exp (2*Λ^2*q₀-Λ*δ)) ≤ χ := by
    have hδ₀ : Real.exp (3*B)*δ = χ/4 := by
      unfold δ
      field_simp [(Real.exp_pos (3*B)).ne']
    have hp₀ : Real.exp (3*B)*B*p=χ/2 := by
      unfold p
      field_simp [hBp.ne',(Real.exp_pos (3*B)).ne'] <;> ring
    have he₀ := mul_le_mul_of_nonneg_left heδ (Real.exp_pos (3*B)).le
    have hp₁ := mul_le_mul_of_nonneg_left hProb (show 0 ≤ Real.exp (3*B)*B by positivity)
    nlinarith only [hδ₀,hp₀,he₀,hp₁]
  have hErr : z*E*Real.exp (3*z) ≤ χ := by
    have hh := mul_le_mul_of_nonneg_left (hSmallE.trans hζχ) hz₀
    have h : z*(χ/(z+1)) ≤ χ := by
      apply le_of_mul_le_mul_right _ (show 0 < z+1 by positivity)
      have he : z*(χ/(z+1))*(z+1)=z*χ := by field_simp [show z+1 ≠ 0 by positivity]
      rw [he]
      nlinarith only [hχ]
    calc
      _ = z*(E*Real.exp (3*z)) := by ring
      _ ≤ _ := hh.trans h
  have hEx' : ((F \ block a J).card : ℝ) ≤ 12*χ*D.card := by
    let U := Real.exp (3*B)*(3*e+δ+B*Real.exp (2*Λ^2*q₀-Λ*δ))+
      Real.exp (1-5*B)+z*E*Real.exp (3*z)
    change _ ≤ pureAtom a J/v*U at hEx
    have hU : 0 ≤ U := by dsimp [U,E]; positivity
    have hAtom := div_le_div_of_nonneg_right (peak_atom_dominates a hJ.1) hv.le
    have hExPeak := hEx.trans (mul_le_mul_of_nonneg_right hAtom hU)
    have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hProduct hFar) hErr)
      (show 0 ≤ peakAtom a/v by positivity)
    have hh' := mul_le_mul_of_nonneg_right hBench₀ (show 0 ≤ 3*χ by positivity)
    change peakAtom a/v*U ≤ _ at hh
    nlinarith only [hExPeak,hh,hh']
  have hAll : ((D \ block a J).card : ℝ) ≤ ε*D.card := by
    have hsub : D \ block a J ⊆ (D \ F) ∪ (F \ block a J) := by
      intro X hX
      obtain ⟨hx,hnot⟩ := Finset.mem_sdiff.mp hX
      by_cases hF : X ∈ F
      · exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨hF,hnot⟩)
      · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,hF⟩)
    have hh : ((D \ block a J).card : ℝ) ≤ ((D \ F).card : ℝ)+((F \ block a J).card : ℝ) :=
      by exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    have hh' := add_le_add sel.loss hEx'
    have hScale := mul_le_mul_of_nonneg_right hηχ hD₀.le
    have hScale' := mul_le_mul_of_nonneg_right hχε hD₀.le
    nlinarith only [hh,hh',hScale,hScale',hD₀]
  refine ⟨J,hSetup.inside_le,hJn,?_,hAll⟩
  have heq : (width a J : ℝ)/a.w-1=((width a J : ℝ)-a.w)/a.w := by field_simp [hw.ne']
  rw [heq,abs_div,abs_of_pos hw,div_le_iff₀ hw]
  exact hNear.trans (by nlinarith only [mul_le_mul_of_nonneg_right hρ₂ hw.le])

/-- Theorem G2. An extremal shifted family in the large deviation window
is relatively close to a pure block at an asymptotically central width. -/
theorem deviation_recovery : Stmt_G2 := by
  intro s hb hd
  have hdev : DeviationRegime s := hd
  obtain ⟨ρ,hρp,hρ⟩ := exists_local_width_scale s hb hdev
  exact deviation_recovery_of_tolerances s hb
    (fun _ hε => eventually_deviation_final_tolerance s hb hdev ρ hρp hρ hε)

end Window.Recover
