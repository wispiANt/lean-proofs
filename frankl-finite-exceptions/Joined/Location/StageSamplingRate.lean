module

public import Joined.Location.LocationStageGeometry

@[expose] public section

namespace Window.Location

open Filter
open scoped Topology

/-- The contraction multiplier is uniformly close to one across
all widths in the path range. -/
theorem location_contraction_rate_uniform {s : Sequence} (hs : s.Base) :
    ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, let a := s.params i
      ∀ m, a.N₀ ≤ m → m ≤ a.r*a.d →
        let p := (a.d:ℝ)/m
        0 ≤ (a.r:ℝ)*p/(1-p) ∧ |(a.r:ℝ)*p/(1-p)-1| ≤ e := by
  intro e he
  have hR : Tendsto (fun i => ((s.params i).r:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.1
  have hSmall := hs.2.2.eventually (gt_mem_nhds (show (0:ℝ)<min 1 (e/4) by positivity))
  filter_upwards [hSmall,hR.eventually_ge_atTop (max 4 (8/e))] with i hθ hr
  intro a m hm hL p
  obtain ⟨hη,hSize⟩ := location_stage_width_bound hs i m hm hL
  have hm' : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have hr₁ : (4:ℝ) ≤ a.r := (le_max_left _ _).trans hr
  have hr₀ : (0:ℝ) < a.r := (by norm_num : (0:ℝ)<4).trans_le hr₁
  have hr₂ : (8:ℝ)/e ≤ a.r := (le_max_right _ _).trans hr
  let η := (((a.r*a.d-m):ℕ):ℝ)/m
  have hη₀ : 0 ≤ η := by unfold η; positivity
  have hEq : (a.r:ℝ)*p = 1+η := by
    unfold p η
    rw [Nat.cast_sub hL,Nat.cast_mul]
    field_simp
    ring
  have hθ₁ : a.θ ≤ 1 := (le_of_lt hθ).trans (min_le_left _ _)
  have hθ₂ : a.θ ≤ e/4 := (le_of_lt hθ).trans (min_le_right _ _)
  have hp₀ : 0 ≤ p := by unfold p; positivity
  have hp₂ : p ≤ 2/(a.r:ℝ) := by
    apply (le_div_iff₀ hr₀).2
    rw [mul_comm,hEq]
    linarith only [hη,hθ₁]
  have hp₃ : p ≤ 1/2 := hp₂.trans ((div_le_iff₀ hr₀).2 (by linarith only [hr₁]))
  have hp₄ : p ≤ e/4 := hp₂.trans ((div_le_iff₀ hr₀).2 (by
    have he' := (div_le_iff₀ he).1 hr₂
    nlinarith only [he']))
  have hD : 0 < 1-p := by linarith only [hp₃]
  have hF : (a.r:ℝ)*p/(1-p)-1 = (η+p)/(1-p) := by rw [hEq]; field_simp; ring
  refine ⟨div_nonneg (mul_nonneg hr₀.le hp₀) hD.le,?_⟩
  rw [hF,abs_of_nonneg (div_nonneg (add_nonneg hη₀ hp₀) hD.le)]
  apply (div_le_iff₀ hD).2
  nlinarith only [hη,hθ₂,hp₄,mul_le_mul_of_nonneg_left hp₃ he.le]

/-- The expansion multiplier is uniformly close to one when the
shortest nonuniform suffix length grows. -/
theorem location_expansion_rate_uniform {s : Sequence} (hs : s.Base) {q : ℕ → ℕ}
    (hq : Tendsto q atTop atTop) :
    ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, let a := s.params i
      ∀ m, a.N₀ ≤ m → m ≤ a.r*a.d →
        let p := (a.d:ℝ)/m
        let k := (a.r:ℝ)*(1-(a.d:ℝ)/(m+1))*p*(1-1/((q i:ℝ)+1))
        0 ≤ k ∧ |k-1| ≤ e := by
  intro e he
  have hR : Tendsto (fun i => ((s.params i).r:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.1
  have hQ : Tendsto (fun i => (q i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hq
  have hSmall := hs.2.2.eventually (gt_mem_nhds (show (0:ℝ) < min 1 (e/3) by positivity))
  filter_upwards [hSmall,hR.eventually_ge_atTop (max 4 (12/e)),hQ.eventually_ge_atTop (6/e)] with i hθ hr hqi
  intro a m hm hL p k
  obtain ⟨hη,hSize⟩ := location_stage_width_bound hs i m hm hL
  let η := (((a.r*a.d-m):ℕ):ℝ)/m
  let p' := (a.d:ℝ)/(m+1)
  let q' := 1/((q i:ℝ)+1)
  have hη₀ : 0 ≤ η := by unfold η; positivity
  have hm' : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have hr₁ : (4:ℝ) ≤ a.r := (le_max_left _ _).trans hr
  have hr₀ : (0:ℝ) < a.r := (by norm_num : (0:ℝ)<4).trans_le hr₁
  have hEq : (a.r:ℝ)*p = 1+η := by
    unfold p η
    rw [Nat.cast_sub hL,Nat.cast_mul]
    field_simp
    ring
  have hθ₁ : a.θ ≤ 1 := (le_of_lt hθ).trans (min_le_left _ _)
  have hθ₂ : a.θ ≤ e/3 := (le_of_lt hθ).trans (min_le_right _ _)
  have hp₀ : 0 ≤ p' := by unfold p'; positivity
  change a.d+2 ≤ m at hSize
  have hp₁ : p' ≤ 1 := by
    unfold p'
    apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast (show a.d ≤ m+1 by omega)
  have hq₀ : 0 ≤ q' := by unfold q'; positivity
  have hq₁ : q' ≤ 1 := by
    unfold q'
    apply div_le_one_of_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) (q i)]) (by positivity)
  have hp₂ : p' ≤ e/6 := by
    have hStep : p' ≤ p := div_le_div_of_nonneg_left (Nat.cast_nonneg a.d) hm'
      (by exact le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
    refine hStep.trans ?_
    have hP : p ≤ 2/(a.r:ℝ) := by
      apply (le_div_iff₀ hr₀).2
      rw [mul_comm,hEq]
      linarith only [hη,hθ₁]
    refine hP.trans ((div_le_iff₀ hr₀).2 ?_)
    have hr' : (12:ℝ)/e ≤ a.r := (le_max_right _ _).trans hr
    have ht := (div_le_iff₀ he).1 hr'
    nlinarith only [ht]
  have hq₂ : q' ≤ e/6 := by
    have h : (6:ℝ)/e ≤ q i := hqi
    unfold q'
    apply (div_le_iff₀ (by positivity)).2
    have ht := (div_le_iff₀ he).1 h
    nlinarith only [ht,he]
  have hk : k = (1+η)*(1-p')*(1-q') := by
    change (a.r:ℝ)*(1-p')*p*(1-q') = _
    rw [mul_right_comm (a.r:ℝ),hEq]
  rw [hk]
  have hfac₀ : 0 ≤ (1-p')*(1-q') := mul_nonneg (sub_nonneg.mpr hp₁) (sub_nonneg.mpr hq₁)
  have hfac₁ : (1-p')*(1-q') ≤ 1 :=
    (mul_le_of_le_one_right (sub_nonneg.mpr hp₁) (sub_le_self _ hq₀)).trans (sub_le_self _ hp₀)
  refine ⟨mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hp₁)) (sub_nonneg.mpr hq₁),?_⟩
  apply abs_le.mpr
  constructor
  · have hLower : (1-p')*(1-q') ≤ (1+η)*((1-p')*(1-q')) :=
      le_mul_of_one_le_left hfac₀ (by linarith only [hη₀])
    nlinarith only [hLower,hp₂,hq₂,he,mul_nonneg hp₀ hq₀]
  · have hUpper := mul_le_mul_of_nonneg_left hfac₁ (show 0 ≤ 1+η by positivity)
    nlinarith only [hUpper,hη,hθ₂,he]

end Window.Location
