module

public import Joined.Recover.LocalWindowSetup
public import Joined.Recover.PrefixGrid

@[expose] public section

open Filter Finset
open scoped Topology

namespace Window.Recover

/-- Sizes and room on both sides for the grid in §10. It uses a rounded
radius and a positive rounded step. -/
structure GridScale (a : Parameters) (J : ℕ) (H s ς : ℝ) (R g B : ℕ) : Prop where
  tilt_pos : 0 < a.ϑ
  tilt_small : a.ϑ ≤ 1
  step_pos : 0 < g
  step_le : g ≤ R
  radius_lower : 17*H*(a.r : ℝ)/a.ϑ^2 ≤ R
  radius_upper : (R : ℝ) ≤ 18*H*(a.r : ℝ)/a.ϑ^2
  step_lower : ς*(a.r : ℝ)/(2*a.ϑ^2) ≤ g
  step_upper : (g : ℝ) ≤ ς*(a.r : ℝ)/a.ϑ^2
  rank_lower : s/a.ϑ ≤ B
  rank_upper : a.ϑ*(B : ℝ) ≤ s+1
  rank_initial : B ≤ J
  left_room : 3*R ≤ width a J
  right_room : 3*R ≤ a.n-width a J
  drift : ∀ k l : ℕ, k+l=a.d → |((k : ℤ)-J)| ≤ B →
    |(k : ℝ)/width a J-1/(a.r : ℝ)| ≤ 3*a.ϑ/a.r ∧
    |(l : ℝ)/(a.n-width a J : ℕ)-1/(a.r : ℝ)| ≤ 3*a.ϑ/a.r

set_option maxHeartbeats 1500000 in
/-- All the grid-scale inequalities hold uniformly over the reference
widths. The conditions are eventually ensured by `v² W → ∞`. -/
theorem eventually_grid_scale (s : Sequence) (hb : s.Base) (hd : DeviationRegime s)
    (ρ : ℕ → ℝ) (hρp : ∀ i, 0 < ρ i) (hρ : LocalWidthScale s ρ)
    (H S ς : ℝ) (hH : 1 ≤ H) (hS : 1 ≤ S) (hς : 0 < ς) (hς' : ς ≤ 1) :
    ∀ᶠ i in atTop, ∀ J, InLocalWindow (s.params i) (ρ i) J →
      let a := s.params i
      GridScale a J H S ς ⌈17*H*(a.r : ℝ)/a.ϑ^2⌉₊
        ⌊ς*(a.r : ℝ)/a.ϑ^2⌋₊ ⌈S/a.ϑ⌉₊ := by
  have hLam := (width_deviation_divergence s hb hd).1
  let C := 108*H+2*(S+1)
  filter_upwards [eventually_local_rank_setup s hb hd ρ hρ 1 (by norm_num),
    (width_deviation_scale s hb hd).2.1.eventually_lt_const (by norm_num : (0 : ℝ) < 1/16),
    hρ.1.eventually_lt_const (by norm_num : (0 : ℝ) < 1/16),
    hLam.eventually (eventually_ge_atTop C),
    hb.2.1.eventually (eventually_ge_atTop ⌈2/ς+16⌉₊),
    width_eventually_geometry s hb hd] with i hsetup hvs hρi hLami hr hgeom J hJ
  let a := s.params i
  let b := Split.pure a J
  let v := a.ϑ
  let R := ⌈17*H*(a.r : ℝ)/v^2⌉₊
  let g := ⌊ς*(a.r : ℝ)/v^2⌋₊
  let B := ⌈S/v⌉₊
  obtain ⟨_,_,hv,hsetup⟩ := hsetup
  have hsetup := hsetup J hJ
  change 0 < v at hv
  change v < 1/16 at hvs
  have hV : v ≤ 1 := by linarith only [hvs]
  have hvsq : v^2 ≤ 1 := by nlinarith only [mul_le_mul hV hV hv.le zero_le_one]
  have hpH : 0 < H := by linarith only [hH]
  have hpS : 0 < S := by linarith only [hS]
  have heR : 2/ς+16 ≤ (a.r : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hr)
  have hr' : (0 : ℝ) < a.r := by
    have h : 0 < 2/ς := by positivity
    linarith only [heR,h]
  have hB₀ : (S/v : ℝ) ≤ B := Nat.le_ceil _
  have hB₁ : v*(B : ℝ) ≤ S+1 := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ S/v by positivity)
    change (B : ℝ) < _ at hh
    have h := mul_le_mul_of_nonneg_left hh.le hv.le
    rw [mul_add,show v*(S/v)=S by field_simp [hv.ne'],mul_one] at h
    linarith only [h,hV]
  have hBig : C ≤ v^2*a.W := by
    have h : v^2*a.W=a.lam*v := by
      change v^2*(a.lam/v)=_
      field_simp [hv.ne']
    rw [h]
    exact hLami
  have hCW : 108*H ≤ v^2*a.W := by dsimp [C] at hBig; linarith only [hBig,hpS]
  have hCS : 2*(S+1) ≤ v^2*a.W := by dsimp [C] at hBig; linarith only [hBig,hpH]
  have hW : 0 < a.W := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg v) hn
    linarith only [hCW,hh,hpH]
  have hR₀ : 17*H*(a.r : ℝ)/v^2 ≤ R := Nat.le_ceil _
  have hR₁ : (R : ℝ) ≤ 18*H*a.r/v^2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 17*H*(a.r : ℝ)/v^2 by positivity)
    change (R : ℝ) < _ at h
    have hAux : 1 ≤ H*a.r/v^2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hv)]
      have hh := mul_le_mul_of_nonneg_right hH hr'.le
      have hp : 0 < 2/ς := by positivity
      linarith only [hh,hp,heR,hvsq]
    nlinarith only [h,hAux,show 18*H*(a.r : ℝ)/v^2=17*H*a.r/v^2+H*a.r/v^2 by ring]
  have hgU : (g : ℝ) ≤ ς*a.r/v^2 := Nat.floor_le (by positivity)
  have hgS : 2 ≤ ς*a.r/v^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hv)]
    have hh := mul_le_mul_of_nonneg_left heR hς.le
    rw [mul_add,show ς*(2/ς)=2 by field_simp [hς.ne']] at hh
    nlinarith only [hh,hvsq,hς]
  have hgL : ς*(a.r : ℝ)/(2*v^2) ≤ g := by
    have h := Nat.lt_floor_add_one (ς*(a.r : ℝ)/v^2)
    change _ < (g : ℝ)+1 at h
    have he : ς*(a.r : ℝ)/(2*v^2)=(ς*a.r/v^2)/2 := by ring
    linarith only [h,hgS,he]
  have hg : 0 < g := by
    exact_mod_cast (lt_of_lt_of_le (show 0 < ς*(a.r : ℝ)/(2*v^2) by positivity) hgL)
  have hgR : g ≤ R := by
    exact_mod_cast (hgU.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hH,hς']) hr'.le) (sq_nonneg v)).trans hR₀))
  have hJlo : (B : ℝ) ≤ J := by
    have hJ := hsetup.inside_large
    have h := mul_le_mul_of_nonneg_right hJ (show 0 ≤ v^2 by positivity)
    have h' := mul_le_mul_of_nonneg_right hB₁ hv.le
    have he := mul_le_mul_of_nonneg_left hV (show 0 ≤ S+1 by positivity)
    have hh : (B : ℝ)*v^2 ≤ (J : ℝ)*v^2 := by nlinarith only [h,hCS,h',he]
    exact le_of_mul_le_mul_right hh (sq_pos_of_pos hv)
  have hNear : |(b.m : ℝ)-a.w| ≤ 3*ρ i*a.w := by
    change |(width (s.params i) J : ℝ)-(s.params i).w| ≤ 3*ρ i*(s.params i).w
    simpa only [Nat.cast_ofNat] using hJ.2
  have hw : 0 ≤ a.w := by change 0 ≤ (a.r : ℝ)*a.W; positivity
  have hm : 0 < b.m := hsetup.cut_pos
  have hN : 0 < b.N := Nat.sub_pos_of_lt hsetup.cut_lt
  have hmR : (0 : ℝ) < b.m := by exact_mod_cast hm
  have hNR : (0 : ℝ) < b.N := by exact_mod_cast hN
  have hwm : a.w/2 ≤ (b.m : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hρi.le hw
    nlinarith only [(abs_le.mp hNear).1,hh,hw]
  have hwN : a.w/2 ≤ (b.N : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hρi.le hw
    have hn : a.w ≤ (a.n : ℝ)/2 := hgeom.2.2.2.1
    have hcast : (b.N : ℝ)=(a.n : ℝ)-b.m := Nat.cast_sub hsetup.cut_lt.le
    nlinarith only [(abs_le.mp hNear).2,hh,hn,hw,hcast]
  have hRbig : (3 : ℝ)*R ≤ a.w/2 := by
    have hh := (le_div_iff₀ (sq_pos_of_pos hv)).mp hR₁
    have hc := mul_le_mul_of_nonneg_right hCW hr'.le
    change (3 : ℝ)*R ≤ (a.r : ℝ)*a.W/2
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hv)
    nlinarith only [hh,hc]
  have hα : 0 ≤ b.α := (by positivity : 0 ≤ 3*v/4).trans hsetup.α_lower
  have hβ : 0 ≤ b.β := (by positivity : 0 ≤ 3*v/4).trans hsetup.β_lower
  have ⟨_,_,hA,hB,_,_⟩ := local_width_geometry a (hb.1 i).1 (hb.1 i).2.2.1
    (hsetup.inside_pos.trans_le hsetup.inside_le) J hsetup.inside_le (ρ i) (hρp i).le
    (by linarith only [hρi]) hNear
  have hαV : b.α ≤ 2*v := by
    apply (div_le_iff₀ hv).mp
    linarith only [(abs_le.mp hA).2,hρi]
  have hβV : b.β ≤ 2*v := by
    apply (div_le_iff₀ hv).mp
    linarith only [(abs_le.mp hB).2,hρi]
  refine ⟨hv,hV,hg,hgR,hR₀,hR₁,hgL,hgU,hB₀,hB₁,by exact_mod_cast hJlo,
    by exact_mod_cast hRbig.trans hwm,by exact_mod_cast hRbig.trans hwN,?_⟩
  intro k l hkl hk
  have hReal : |(k : ℝ)-J| ≤ B := by exact_mod_cast hk
  have hOutside : |(l : ℝ)-b.g|=|(k : ℝ)-J| := by
    have hh : (b.g : ℝ)=(a.d : ℝ)-J := Nat.cast_sub hsetup.inside_le
    have he : (k : ℝ)+l=a.d := by exact_mod_cast hkl
    rw [hh,show (l : ℝ)-(a.d-J)= -((k : ℝ)-J) by linarith only [he],abs_neg]
  have hLin : (B : ℝ)*(a.r : ℝ) ≤ v*(a.w/2) := by
    have h := mul_le_mul_of_nonneg_right hB₁ hr'.le
    have hS := mul_le_mul_of_nonneg_right hCS hr'.le
    change (B : ℝ)*(a.r : ℝ) ≤ v*((a.r : ℝ)*a.W/2)
    apply le_of_mul_le_mul_right _ hv
    nlinarith only [h,hS]
  have hL := hLin.trans (mul_le_mul_of_nonneg_left hwm hv.le)
  have hR := hLin.trans (mul_le_mul_of_nonneg_left hwN hv.le)
  have hLeft : |((k : ℝ)-J)/b.m| ≤ v/a.r := by
    rw [abs_div,abs_of_pos hmR,div_le_div_iff₀ hmR hr']
    exact (mul_le_mul_of_nonneg_right hReal hr'.le).trans hL
  have hRight : |((l : ℝ)-b.g)/b.N| ≤ v/a.r := by
    rw [abs_div,abs_of_pos hNR,div_le_div_iff₀ hNR hr',hOutside]
    exact (mul_le_mul_of_nonneg_right hReal hr'.le).trans hR
  have hCalcL : (k : ℝ)/b.m-1/(a.r : ℝ)=((k : ℝ)-J)/b.m-b.α/a.r := by
    unfold Split.α Split.a
    change (k : ℝ)/b.m-1/(a.r : ℝ)=((k : ℝ)-J)/b.m-(1-a.r*((J : ℝ)/b.m))/a.r
    field_simp [hmR.ne',hr'.ne'] <;> ring
  have hCalcR : (l : ℝ)/b.N-1/(a.r : ℝ)=((l : ℝ)-b.g)/b.N+b.β/a.r := by
    unfold Split.β Split.e
    field_simp [hNR.ne',hr'.ne'] <;> ring
  change |(k : ℝ)/b.m-1/(a.r : ℝ)| ≤ 3*v/a.r ∧ |(l : ℝ)/b.N-1/(a.r : ℝ)| ≤ 3*v/a.r
  rw [hCalcL,hCalcR]
  constructor
  · calc
      _ ≤ |((k : ℝ)-J)/b.m|+|b.α/a.r| := abs_sub _ _
      _ ≤ v/a.r+2*v/a.r := add_le_add hLeft (by
        rw [abs_of_nonneg (div_nonneg hα hr'.le)]
        exact div_le_div_of_nonneg_right hαV hr'.le)
      _ = _ := by ring
  · calc
      _ ≤ |((l : ℝ)-b.g)/b.N|+|b.β/a.r| := abs_add_le _ _
      _ ≤ v/a.r+2*v/a.r := add_le_add hRight (by
        rw [abs_of_nonneg (div_nonneg hβ hr'.le)]
        exact div_le_div_of_nonneg_right hβV hr'.le)
      _ = _ := by ring

end Window.Recover
