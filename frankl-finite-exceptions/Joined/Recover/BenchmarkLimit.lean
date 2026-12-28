module

public import Joined.Recover.BenchmarkEstimate
public import Joined.Recover.LocalSlopeLimit
public import Joined.Recover.PeakLocal

@[expose] public section

open Filter Finset
open scoped Topology

namespace Window.Recover

set_option maxHeartbeats 1500000 in
/-- The benchmark in (10.3), in an eventual inequality for every tolerance. -/
theorem eventually_deviation_benchmark (s : Sequence) (hb : s.Base) (hd : DeviationRegime s)
    (ρ : ℕ → ℝ) (hρ₀ : ∀ i, 0 < ρ i) (hρ : LocalWidthScale s ρ)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∀ᶠ i in atTop,
      (1-ε)*peakAtom (s.params i) ≤
        2*(s.params i).ϑ*((s.family i).card : ℝ) := by
  let τ := ε/8
  let A := max 1 (-Real.log τ)
  have hτ : 0 < τ := by positivity
  have hτ' : τ ≤ 1/8 := by dsimp [τ]; linarith only [hε₁]
  have hAp : 1 ≤ A := le_max_left _ _
  have hA : 0 ≤ A := by linarith only [hAp]
  have hExp : Real.exp (-A) ≤ τ := by
    rw [← Real.exp_log hτ]
    exact Real.exp_le_exp.mpr (by linarith only [le_max_right 1 (-Real.log τ)])
  have hM₀ : 0 < 16*(A+1)^2/τ := by positivity
  obtain ⟨hVW,_,_⟩ := width_deviation_divergence s hb hd
  filter_upwards [eventually_local_peak s hb hd ρ hρ,
    eventually_local_rank_setup s hb hd ρ hρ 1 (by norm_num),
    eventually_local_slope_upper s hb hd ρ hρ hτ,
    (width_deviation_scale s hb hd).2.1.eventually_lt_const (by norm_num : (0 : ℝ) < 1),
    hρ.1.eventually_lt_const (by norm_num : (0 : ℝ) < 1/16),
    hb.2.1.eventually (eventually_ge_atTop 16),
    hVW.eventually (eventually_ge_atTop (16*(A+1)^2/τ))]
    with i hPeak hSetup hSlope hsmall hρi hR hBig
  let a := s.params i
  let v := a.ϑ
  obtain ⟨J,hJ,hAtom,hw⟩ := hPeak
  let b := Split.pure a J
  let S := ⌊A/v⌋₊
  let M := a.W/2
  have hlocal : InLocalWindow a (ρ i) J := by
    have hwp : 0 ≤ a.w := by
      by_contra! hn
      have hbad := mul_neg_of_pos_of_neg (show 0 < 2*ρ i by positivity [hρ₀ i]) hn
      exact (not_lt_of_ge (abs_nonneg _)) (hw.trans_lt hbad)
    refine ⟨hJ,hw.trans ?_⟩
    norm_num only [Nat.cast_ofNat]
    nlinarith only [mul_nonneg (hρ₀ i).le hwp]
  obtain ⟨_,_,hv,hS₀⟩ := hSetup
  change 0 < v at hv
  change v < 1 at hsmall
  change 16 ≤ a.r at hR
  have hs := hS₀ J hlocal
  have ha : a.Valid := (hb.1 i).1
  have hu : 0 ≤ a.u := (hb.1 i).2.2.1
  have hdpos : 0 < a.d := hs.inside_pos.trans_le hs.inside_le
  have hdle : a.d ≤ a.n := (Nat.le_add_left _ _).trans ha.2.2
  have hBig' : 16*(A+1)^2/τ ≤ v^2*a.W := by
    have he : v^2*a.W=a.lam*v := by
      change v^2*(a.lam/v)=_
      field_simp [hv.ne']
    rw [he]
    exact hBig
  have hW : 0 < a.W := by
    by_contra! hh
    exact (not_le_of_gt hM₀) (hBig'.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg v) hh))
  have hG : M ≤ b.g := by
    have ⟨_,_,_,_,_,h⟩ := local_width_geometry a ha hu hdpos J hs.inside_le (ρ i)
      (hρ₀ i).le (by linarith only [hρi]) hlocal.2
    have hh := mul_le_mul_of_nonneg_right hρi.le hW.le
    change a.W/2 ≤ b.g
    nlinarith only [hh,h,hW]
  have hmJ : M ≤ (width a J : ℝ)-J := by
    have h : J ≤ a.r*J := Nat.le_mul_of_pos_left J (show 0 < a.r by omega)
    have hr2 : 2*J ≤ a.r*J := Nat.mul_le_mul_right J (by omega)
    have hR' : (2 : ℝ)*J ≤ (a.r : ℝ)*J := by exact_mod_cast hr2
    change a.W/2 ≤ (width a J : ℝ)-J
    rw [width,Nat.cast_add,Nat.cast_mul]
    linarith only [hs.inside_large,hR',Nat.cast_nonneg (α := ℝ) a.t]
  have hNg : M ≤ (b.N : ℝ)-b.g := by
    have hR' : (16 : ℝ) ≤ a.r := by exact_mod_cast hR
    have hRp : (0 : ℝ) < a.r := by linarith only [hR']
    have hNp : (0 : ℝ) < b.N := by exact_mod_cast (Nat.sub_pos_of_lt hs.cut_lt)
    have hh := (hs.rates J (a.d-J) (by exact Nat.add_sub_of_le (show J ≤ a.d from hs.inside_le)) (by omega)).2
    change (b.g : ℝ)/b.N ≤ 6/(a.r : ℝ) at hh
    have he := (div_le_div_iff₀ hNp hRp).mp hh
    have he' := mul_le_mul_of_nonneg_right hR' (Nat.cast_nonneg (α := ℝ) b.g)
    nlinarith only [hG,he,he',hNp]
  have hS₁ : (S : ℝ)+1 ≤ (A+1)/v := by
    have h := Nat.floor_le (show 0 ≤ A/v by positivity)
    change (S : ℝ) ≤ A/v at h
    have hh := (le_div_iff₀ hv).mp h
    apply (le_div_iff₀ hv).mpr
    nlinarith only [hh,hsmall]
  have hAS : A ≤ v*((S : ℝ)+1) := by
    have hh := (div_lt_iff₀ hv).mp (Nat.lt_floor_add_one (A/v))
    dsimp [S]
    nlinarith only [hh]
  have hScale : 16*(A+1)^2 ≤ τ*(v^2*a.W) := by
    have h := (div_le_iff₀ hτ).mp hBig'
    nlinarith only [h]
  have h8 : 8*((S : ℝ)+1)^2/M ≤ τ := by
    have hh := (le_div_iff₀ hv).mp hS₁
    have hsq := mul_le_mul hh hh (by positivity : 0 ≤ ((S : ℝ)+1)*v) (by positivity : 0 ≤ A+1)
    have hq : (16*((S : ℝ)+1)^2)*v^2 ≤ (τ*a.W)*v^2 := by
      nlinarith only [hsq,hScale]
    apply (div_le_iff₀ (show 0 < M by dsimp [M]; positivity)).mpr
    have h := le_of_mul_le_mul_right hq (sq_pos_of_pos hv)
    dsimp [M]
    linarith only [h]
  have hSmall : (S : ℝ)+1 ≤ M/2 := by
    have h := (div_le_iff₀ (show 0 < M by dsimp [M]; positivity)).mp h8
    have h' := mul_le_mul_of_nonneg_right hτ' (show 0 ≤ M by dsimp [M]; positivity)
    have hSpos : (1 : ℝ) ≤ (S : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg S)
    have hlin := mul_le_mul_of_nonneg_right hSpos (show 0 ≤ (S : ℝ)+1 by positivity)
    nlinarith only [h,h',hlin]
  have h := benchmark_truncated a J S hs.cut_lt.le hs.inside_le hdle (show 0 < M by
    dsimp [M]; positivity) hs.inside_large hmJ hG hNg hSmall hv hs.slope_lower
      (hSlope J hlocal) hA hAS h8
  change pureAtom a J*Real.exp (-τ)*(1-Real.exp (-A))/((2+τ)*v) ≤ (block a J).card at h
  have hD : (block a J).card ≤ (s.family i).card :=
    (hb.1 i).2.2.2.2.2.2 J hs.cut_lt.le
  have hD' : ((block a J).card : ℝ) ≤ (s.family i).card := by exact_mod_cast hD
  rw [hAtom] at h
  have hh := (div_le_iff₀ (show 0 < (2+τ)*v by positivity)).mp (h.trans hD')
  have hExp₀ : 1-τ ≤ Real.exp (-τ) := by linarith only [Real.add_one_le_exp (-τ)]
  have hExp₁ : 1-τ ≤ 1-Real.exp (-A) := by linarith only [hExp]
  have hExp₂ := mul_le_mul hExp₀ hExp₁ (show 0 ≤ 1-τ by linarith only [hτ'])
    (Real.exp_pos _).le
  have hCoef : (1-ε)*(2+τ) ≤ 2*((1-τ)*(1-τ)) := by
    have hh : 0 ≤ ε*τ := mul_nonneg hε.le hτ.le
    nlinarith only [hh,show τ=ε/8 from rfl,sq_nonneg τ,hε]
  have hP : 0 ≤ peakAtom a := (peak_atom_positive a ha).le
  have hprod := mul_le_mul_of_nonneg_right (hCoef.trans
    (mul_le_mul_of_nonneg_left hExp₂ (by norm_num : (0 : ℝ) ≤ 2))) hP
  have hTwo := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 2 by norm_num)
  have hFin : ((1-ε)*peakAtom a)*(2+τ) ≤
      (2*v*((s.family i).card : ℝ))*(2+τ) := by
    nlinarith only [hprod,hTwo]
  exact le_of_mul_le_mul_right hFin (show 0 < 2+τ by positivity)

end Window.Recover
