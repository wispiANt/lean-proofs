module

public import Joined.Recover.LocalSlopeBounds
public import Joined.Recover.LocalWidthGeometry
public import Joined.Recover.WidthDeviationGeometry

@[expose] public section

open Filter Finset
open scoped Topology

namespace Window.Recover

/-- Uniform finite size and slope facts for a width in the shrinking
large-deviation window. -/
structure LocalRankSetup (a : Parameters) (J Y : ℕ) : Prop where
  cut_pos : 0 < width a J
  cut_lt : width a J < a.n
  inside_le : J ≤ a.d
  inside_pos : 0 < J
  inside_lt : J < width a J
  outside_pos : 0 < (Split.pure a J).g
  outside_lt : (Split.pure a J).g < (Split.pure a J).N
  inside_large : a.W/2 ≤ (J : ℝ)
  α_lower : 3*a.ϑ/4 ≤ (Split.pure a J).α
  β_lower : 3*a.ϑ/4 ≤ (Split.pure a J).β
  slope_lower : a.ϑ ≤ centeredRankSlope (Split.pure a J)
  slope_upper : centeredRankSlope (Split.pure a J) ≤ 3*a.ϑ
  short_inside : 2*Y ≤ width a J
  short_outside : 2*Y ≤ a.n-width a J
  rates : ∀ k l : ℕ, k+l=a.d → k ≤ 2*J →
    (k : ℝ)/width a J ≤ 6/(a.r : ℝ) ∧ (l : ℝ)/(a.n-width a J : ℕ) ≤ 6/(a.r : ℝ)

set_option maxHeartbeats 1200000 in
/-- Choose a short-prefix length covering a fixed number of local cells.
The choice works uniformly at all reference widths. -/
theorem eventually_local_rank_setup (s : Sequence) (hb : s.Base) (hd : DeviationRegime s)
    (ρ : ℕ → ℝ) (hρ : LocalWidthScale s ρ) (B : ℝ) (hB : 1 ≤ B) :
    ∀ᶠ i in atTop, let a := s.params i
      let Y := ⌈B*(a.r : ℝ)/a.ϑ^2⌉₊
      (a.r : ℝ)*(B/a.ϑ^2) ≤ Y ∧ (Y : ℝ) ≤ 2*B*a.r/a.ϑ^2 ∧
      0 < a.ϑ ∧ (∀ J, InLocalWindow a (ρ i) J → LocalRankSetup a J Y) := by
  obtain ⟨hp,hv,_⟩ := width_deviation_scale s hb hd
  obtain ⟨hLV,hL,_⟩ := width_deviation_divergence s hb hd
  have hR := hb.2.1.eventually (eventually_ge_atTop 16)
  filter_upwards [hp,hv.eventually_lt_const (show (0 : ℝ) < 1/16 by norm_num),
    hρ.1.eventually_lt_const (show (0 : ℝ) < 1/16 by norm_num),
    hρ.2.1.eventually (eventually_ge_atTop 1),
    hLV.eventually (eventually_ge_atTop (8*B)),
    hL.eventually (eventually_ge_atTop 1),hR,width_eventually_geometry s hb hd]
    with i hvp hvs hrho hScale hLv hLi hr hgeom
  let a := s.params i
  let v := a.ϑ
  let ρ₀ := ρ i
  let Y := ⌈B*(a.r : ℝ)/v^2⌉₊
  obtain ⟨hn,hnr,hdn,hw,_,_⟩ := hgeom
  obtain ⟨ha,_,hu,_,_,_,_⟩ := hb.1 i
  change a.Valid at ha
  change 16 ≤ a.r at hr
  change a.n ≤ a.r*a.d at hn
  change a.w ≤ (a.n : ℝ)/2 at hw
  change 0 < v at hvp
  change v < 1/16 at hvs
  have hρ₀ : 0 < ρ₀ := by
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg h hvp.le
    have hh' := mul_nonpos_of_nonpos_of_nonneg hh (show 0 ≤ a.lam by linarith only [hLi])
    change 1 ≤ ρ₀*v*a.lam at hScale
    linarith only [hScale,hh']
  have hR : (0 : ℝ) < a.r := by exact_mod_cast (by omega : 0 < a.r)
  have hR' : (16 : ℝ) ≤ a.r := by exact_mod_cast hr
  have hdp : 0 < a.d := by
    by_contra! h
    have hd' : a.d=0 := by omega
    change a.Valid at ha
    have ht : 1 ≤ a.t := ha.2.1
    have htN : a.t+a.d ≤ a.n := ha.2.2
    simp [hd'] at hn
    omega
  have hwp : 0 < a.w := by
    rw [(width_center_identities a ha hu hdp).2.2.2.2.1]
    have ht : (0 : ℝ) < a.t := by exact_mod_cast (by have ht : 1 ≤ a.t := ha.2.1; omega : 0 < a.t)
    exact div_pos ht hvp
  have hW : 0 < a.W := div_pos (by linarith only [hLi]) hvp
  have hYlower : (a.r : ℝ)*(B/v^2) ≤ Y := by
    rw [show (a.r : ℝ)*(B/v^2) = B*a.r/v^2 by ring]
    exact Nat.le_ceil _
  have hbscale : 1 ≤ B*(a.r : ℝ)/v^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hvp)]
    have hh := mul_le_mul_of_nonneg_right hB hR.le
    have hh' := pow_le_pow_left₀ hvp.le (show v ≤ 1 by linarith only [hvs]) 2
    rw [one_pow] at hh'
    linarith only [hh,hh',hR']
  have hYupper : (Y : ℝ) ≤ 2*B*a.r/v^2 := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ B*(a.r : ℝ)/v^2 by positivity)
    change (Y : ℝ) < _ at hh
    nlinarith only [hh,hbscale,show 2*B*(a.r : ℝ)/v^2=2*(B*a.r/v^2) by ring]
  refine ⟨hYlower,hYupper,hvp,?_⟩
  intro J hJ
  let b := Split.pure a J
  obtain ⟨hJ,hwidth⟩ := hJ
  change J ∈ feasibleWidths a at hJ
  have hJd : J ≤ a.d := by
    have h : J < a.d+1 := mem_range.mp (mem_filter.mp hJ).1
    omega
  have hρω : ρ₀ ≤ 1/12 := by linarith only [hrho]
  have hwidth' : |(b.m : ℝ)-a.w| ≤ 3*ρ₀*a.w := hwidth
  have ⟨hmp,hmn,hα,hβ,hK,hG⟩ := local_width_geometry a ha hu hdp J hJd ρ₀ hρ₀.le hρω hwidth
  have hjW : a.W/2 ≤ J := by
    have hh := (abs_le.mp hK).1
    have h : 1/2 ≤ (J : ℝ)/a.W := by linarith only [hh,hrho,hvs]
    have h' := (le_div_iff₀ hW).mp h
    linarith only [h']
  have hJp : 0 < J := by
    exact_mod_cast (show (0 : ℝ) < J by linarith only [hjW,hW])
  have hJm : J < b.m := by
    change J < a.t+a.r*J
    have ht : 1 ≤ a.t := ha.2.1
    have hR := Nat.le_mul_of_pos_left J (by omega : 0 < a.r)
    omega
  have hgp : 0 < b.g := by
    have h : 0 < (b.g : ℝ) := by
      have hh : (0 : ℝ) < (1-3*ρ₀)*a.W := mul_pos (by linarith only [hrho]) hW
      exact hh.trans_le hG
    exact_mod_cast h
  have hα₀ : 3*v/4 ≤ b.α := by
    have hh := (abs_le.mp hα).1
    have h : 3/4 ≤ b.α/v := by linarith only [hh,hrho]
    nlinarith only [(le_div_iff₀ hvp).mp h]
  have hβ₀ : 3*v/4 ≤ b.β := by
    have hh := (abs_le.mp hβ).1
    have h : 3/4 ≤ b.β/v := by linarith only [hh,hrho]
    nlinarith only [(le_div_iff₀ hvp).mp h]
  have hα₁ : b.α ≤ 5*v/4 := by
    have hh := (abs_le.mp hα).2
    have h : b.α/v ≤ 5/4 := by linarith only [hh,hrho]
    nlinarith only [(div_le_iff₀ hvp).mp h]
  have hβ₁ : b.β ≤ 5*v/4 := by
    have hh := (abs_le.mp hβ).2
    have h : b.β/v ≤ 5/4 := by linarith only [hh,hrho]
    nlinarith only [(div_le_iff₀ hvp).mp h]
  have hNp : (0 : ℝ) < b.N := by exact_mod_cast (Nat.sub_pos_of_lt hmn)
  have hmpR : (0 : ℝ) < b.m := by exact_mod_cast hmp
  have hG' : (a.r : ℝ)*b.g ≤ 2*b.N := by
    have hh : (a.r : ℝ)*b.g/b.N ≤ 2 := by
      have hβ : b.β ≤ 1 := by linarith only [hβ₁,hvs]
      have hE : b.β=(a.r : ℝ)*b.g/b.N-1 := by unfold Split.β Split.e; ring
      linarith only [hE,hβ]
    exact (div_le_iff₀ hNp).mp hh
  have hgN : b.g < b.N := by
    have hh : (b.g : ℝ) < b.N := by
      have hh' := mul_le_mul_of_nonneg_right hR' (Nat.cast_nonneg b.g)
      linarith only [hG',hh',hNp]
    exact_mod_cast hh
  have hS := local_slope_bounds b hr hJp hJm hgp hgN hvp hvs.le hα₀ hα₁ hβ₀ hβ₁
  have hmLo : 3*a.w/4 ≤ b.m := by
    have h := mul_le_mul_of_nonneg_right hrho.le hwp.le
    linarith only [(abs_le.mp hwidth').1,h]
  have hNLo : 3*a.w/4 ≤ b.N := by
    have hh : (b.N : ℝ) = (a.n : ℝ)-b.m := Nat.cast_sub hmn.le
    have h := mul_le_mul_of_nonneg_right hrho.le hwp.le
    linarith only [(abs_le.mp hwidth').2,h,hh,hw]
  have hYb : (2 : ℝ)*Y ≤ 3*a.w/4 := by
    have h : 8*B ≤ v^2*a.W := by
      change 8*B ≤ a.lam*v at hLv
      have he : v^2*a.W=a.lam*v := by
        change v^2*(a.lam/v)=_
        field_simp [hvp.ne']
      exact he.symm ▸ hLv
    have hh := mul_le_mul_of_nonneg_right h hR.le
    have he : 4*B*(a.r : ℝ)/v^2 ≤ (a.r : ℝ)*a.W/2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hvp)]
      nlinarith only [hh]
    change (2 : ℝ)*Y ≤ 3*((a.r : ℝ)*a.W)/4
    have hpos : 0 < (a.r : ℝ)*a.W := mul_pos hR hW
    nlinarith only [hYupper,he,hpos,show 2*(2*B*(a.r : ℝ)/v^2)=4*B*a.r/v^2 by ring]
  refine ⟨hmp,hmn,hJd,hJp,hJm,hgp,hgN,hjW,hα₀,hβ₀,hS.1,hS.2,
    by exact_mod_cast hYb.trans hmLo,by exact_mod_cast hYb.trans hNLo,?_⟩
  intro k l hkl hk
  have hmk : (a.r : ℝ)*J ≤ b.m := by
    change (a.r : ℝ)*J ≤ (width a J : ℝ)
    rw [width,Nat.cast_add,Nat.cast_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg a.t)
  have hmol : (b.m : ℝ) ≤ 2*b.N := by
    have hh := (abs_le.mp hwidth').2
    have h := mul_le_mul_of_nonneg_right hrho.le hwp.le
    linarith only [hh,h,hNLo]
  have hkR : (k : ℝ) ≤ 2*J := by exact_mod_cast hk
  change k+l=a.d at hkl
  have hlR : (l : ℝ) ≤ (b.g : ℝ)+J := by
    exact_mod_cast (show l ≤ b.g+J by change l ≤ a.d-J+J; omega)
  change (k : ℝ)/b.m ≤ 6/(a.r : ℝ) ∧ (l : ℝ)/b.N ≤ 6/(a.r : ℝ)
  rw [div_le_div_iff₀ hmpR hR,div_le_div_iff₀ hNp hR]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right hkR hR.le,hmk,hmpR]
  · nlinarith only [mul_le_mul_of_nonneg_right hlR hR.le,hG',hmk,hmol,hNp]

end Window.Recover
