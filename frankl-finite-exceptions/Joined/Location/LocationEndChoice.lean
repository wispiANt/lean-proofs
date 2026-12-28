module

public import Joined.Location.AuxiliaryWidth
public import Joined.Location.EndTestScales

@[expose] public section

namespace Window.Location

open Filter
open scoped Topology

noncomputable def locationEndSteps (a : Parameters) (ε : ℝ) : ℕ :=
  ⌊(a.t:ℝ)-3*ε*a.r⌋₊

theorem location_lam_eventually_above_two_thirds {s : Sequence} (h : LocationCase s) :
    ∀ᶠ i in atTop, (67/100:ℝ) ≤ (s.params i).lam := by
  rcases h with ⟨L,hL,hLog⟩ | hΔ
  · have h₀ : (67/100:ℝ) < Real.log 2 := by
      have h := Real.log_two_gt_d9
      linarith
    exact (hL.2.eventually (lt_mem_nhds (h₀.trans_le hLog))).mono fun _ h => h.le
  · exact hΔ.1.eventually_ge_atTop _

theorem location_end_step_properties {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000) :
    ∀ᶠ i in atTop, let a := s.params i
      locationEndSteps a ε ≤ a.t ∧
      ((a.t-locationEndSteps a ε:ℕ):ℝ)/a.r ≤ 3*ε+1 := by
  filter_upwards [location_lam_eventually_above_two_thirds hCase] with i hL
  let a := s.params i
  let h := locationEndSteps a ε
  have hr : 1 ≤ a.r := (by decide : 1 ≤ 3).trans (hs.1 i).1.1
  have hr' : (1:ℝ) ≤ a.r := by exact_mod_cast hr
  have hr₀ : (0:ℝ) < a.r := zero_lt_one.trans_le hr'
  have ht : 3*ε*(a.r:ℝ) ≤ a.t := by
    rw [show (a.t:ℝ) = a.lam*a.r by unfold Parameters.lam; field_simp]
    · exact mul_le_mul_of_nonneg_right (by linarith [hL]) hr₀.le
  have hf : (h:ℝ) ≤ (a.t:ℝ)-3*ε*a.r := Nat.floor_le (sub_nonneg.mpr ht)
  have hg : (a.t:ℝ)-3*ε*a.r < (h:ℝ)+1 := Nat.lt_floor_add_one _
  have hle : h ≤ a.t := by
    have hh := hf.trans (sub_le_self _ (by positivity : 0 ≤ 3*ε*a.r))
    exact_mod_cast hh
  refine ⟨hle,?_⟩
  change ((a.t-h:ℕ):ℝ)/a.r ≤ 3*ε+1
  rw [Nat.cast_sub hle,div_le_iff₀ hr₀]
  nlinarith only [hg,hr']

end Window.Location

namespace Window.Location

open Filter Finset
open scoped Topology

noncomputable def locationCellWidth (a : Parameters) (ε : ℝ) : ℕ :=
  ⌊ε*(a.r:ℝ)/2⌋₊

/-- The concrete end cells have positive size, enough unused space
for H's admissibility, and size comparable to r at fixed ε. -/
theorem location_end_cells_geometry {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000) :
    ∀ᶠ i in atTop, let a := s.params i
      let L := a.r*a.d
      let h := locationEndSteps a ε
      let q := locationCellWidth a ε
      0 < q ∧ q ≤ a.r ∧ q ≤ L ∧ h+2*q ≤ a.t ∧
      ε*(a.r:ℝ) ≤ ((a.t-h-2*q:ℕ):ℝ) ∧
      ∀ x : Fin L, ε*(a.r:ℝ)/4 ≤
        ((univ.filter fun y : Fin L => cellIndex q y = cellIndex q x).card:ℝ) ∧
        ((univ.filter fun y : Fin L => cellIndex q y = cellIndex q x).card:ℝ) ≤ ε*(a.r:ℝ) := by
  let r i := (s.params i).r
  have hR : Tendsto (fun i => (r i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs.2.1
  have hFour := hR.eventually_ge_atTop (4/ε)
  filter_upwards [hFour,(parameter_growth hs).2.eventually_gt_atTop 0,
    location_lam_eventually_above_two_thirds hCase] with i h4 hd hLam
  let a := s.params i
  have hR0 : 0 < (s.params i).r := (by decide : 0 < 3).trans_le (hs.1 i).1.1
  have hr : (0:ℝ) < a.r := by exact_mod_cast hR0
  have h4' : (4:ℝ)/ε ≤ a.r := h4
  have hF : 4 ≤ ε*(a.r:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).1 h4'
  have ht : 3*ε*(a.r:ℝ) ≤ a.t := by
    have he : (3*ε) ≤ a.lam := by linarith only [hε₁,hLam]
    have h := mul_le_mul_of_nonneg_right he hr.le
    rwa [Parameters.lam,div_mul_cancel₀ _ hr.ne'] at h
  obtain ⟨hq,hqL,hslack,hPay,hFiber⟩ := end_test_rounding a.r a.d a.t ε hε hε₁ hd hF ht
  refine ⟨hq,?_,hqL,hslack,hPay,hFiber⟩
  have hq' : (locationCellWidth a ε:ℝ) ≤ ε*(a.r:ℝ)/2 := Nat.floor_le (by positivity)
  have hq'' : (locationCellWidth a ε:ℝ) ≤ a.r :=
    hq'.trans (by nlinarith only [mul_le_mul_of_nonneg_right hε₁ hr.le])
  exact_mod_cast hq''

end Window.Location
