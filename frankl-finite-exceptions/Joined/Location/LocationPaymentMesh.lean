module

public import Joined.Location.BaselinePayment
public import Joined.Location.LocationStageGeometry

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

/-- A cell-constant upper weight stays flat on a growing end interval
on every expansion mesh of any allowable cap path. -/
theorem location_payment_mesh_flat {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000) (H : ℕ → ℕ) (hH : ∀ i, H i ≤ (s.params i).t)
    (w : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ)
    (hw : ∀ᶠ i in atTop, ∀ x y, cellIndex (locationCellWidth (s.params i) ε) x =
      cellIndex (locationCellWidth (s.params i) ε) y → w i x = w i y) :
    let q i := locationCellWidth (s.params i) ε/2
    Tendsto q atTop atTop ∧ ∀ᶠ i in atTop, let a := s.params i
      let M := pathCoreWidth a (H i)
      ∀ j < pathExpansionCount a (H i), let m := M+j
        ∀ x y : Fin m, m-q i ≤ x.val → m-q i ≤ y.val →
          meshProbability (path_widths hs i (H i) (hH i)).2.2.2.2.2 (w i) x =
          meshProbability (path_widths hs i (H i) (hH i)).2.2.2.2.2 (w i) y := by
  intro Q
  have hR : Tendsto (fun i => ((s.params i).r:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.1
  constructor
  · apply tendsto_atTop.2
    intro n
    filter_upwards [hR.eventually_ge_atTop (4*n/ε)] with i hi
    have he : (4:ℝ)*n ≤ ε*((s.params i).r:ℝ) := by
      have hh := (div_le_iff₀ hε).1 hi
      linarith only [hh]
    change n ≤ locationCellWidth (s.params i) ε/2
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
    unfold locationCellWidth
    apply Nat.le_floor
    push_cast
    linarith only [he]
  · filter_upwards [hw,location_end_cells_geometry hs hCase ε hε hε₁,
      hs.2.2.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with i hi hGeo θ
    intro a M j hj m x y hx hy
    let L := a.r*a.d
    let q := locationCellWidth a ε
    obtain ⟨_,hL,hM,_,_,hL₀⟩ := path_widths hs i (H i) (hH i)
    have hLm : m ≤ L := by change M+pathExpansionCount a (H i) = L at hL; change M+j ≤ L; omega
    have hm : a.N₀ ≤ m := hM.trans (Nat.le_add_right _ _)
    obtain ⟨hη,hS⟩ := location_stage_width_bound hs i m hm hLm
    have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hHalf : L ≤ 2*m := by
      apply Nat.le_of_lt
      have h := (div_lt_iff₀ hm').1 (hη.trans_lt θ)
      rw [Nat.cast_sub hLm] at h
      exact_mod_cast (show (L:ℝ) < 2*m by linarith only [h])
    have hQ : 2*Q i ≤ q := by
      change 2*(q/2) ≤ q
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    have hWidth : L*Q i ≤ m*q := calc
      _ ≤ (2*m)*Q i := Nat.mul_le_mul_right _ hHalf
      _ = m*(2*Q i) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hQ
    apply mesh_probability_suffix_flat hL₀ hWidth (w i) _ x y hx hy
    intro p q' hp hq'
    exact hi p q' (cell_index_constant_on_last_labels hGeo.1 hGeo.2.2.1 p q' hp hq')

/-- Both legs can pay their baseline marginal masses after the
prescribed initial end spend. -/
theorem location_remaining_payment_mass {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000) :
    ∀ᶠ i in atTop, let a := s.params i
      let h := locationEndSteps a ε-locationExtremeSteps a ε
      (2/3:ℝ) ≤ (h:ℝ)/a.r ∧
      (h:ℝ)/a.r ≤ (pathExpansionCount a h:ℝ)/a.r := by
  have hR : Tendsto (fun i => ((s.params i).r:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.1
  filter_upwards [location_lam_eventually_above_two_thirds hCase,
    location_extreme_spend_scale hs ε hε,location_extreme_step_properties hs hCase ε hε hε₁,
    location_end_step_properties hs hCase ε hε hε₁,hR.eventually_ge_atTop 4000] with i hLam hI hZ hEnd hR
  let a := s.params i
  let t := locationEndSteps a ε
  let k := locationExtremeSteps a ε
  let h := t-k
  have hr : (0:ℝ) < a.r := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4000) hR
  have hLam' : (67/100:ℝ)*a.r ≤ a.t := (le_div_iff₀ hr).1 hLam
  have hI' : (k:ℝ) ≤ ε/16*a.r := (div_le_iff₀ hr).1 hI.2
  have hT : (a.t:ℝ)-3*ε*a.r < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have hK : k ≤ t := hZ.2.1
  have hH : h ≤ a.t := (Nat.sub_le _ _).trans hEnd.1
  have ht : (2/3:ℝ) ≤ (h:ℝ)/a.r := by
    apply (le_div_iff₀ hr).2
    rw [show (h:ℝ) = (t:ℝ)-k from Nat.cast_sub hK]
    nlinarith only [hLam',hI',hT,mul_le_mul_of_nonneg_right hε₁ hr.le,
      mul_le_mul_of_nonneg_left (show (4000:ℝ) ≤ a.r from hR) (show (0:ℝ) ≤ 1/4000 by norm_num)]
  obtain ⟨hN,hL,_,_,_,_⟩ := path_widths hs i h hH
  have hn : a.n ≤ a.r*a.d := by exact_mod_cast sub_nonneg.mp (hs.1 i).2.2.1
  have hQ : h ≤ pathExpansionCount a h := by
    change pathCoreWidth a h+h = a.n at hN
    change pathCoreWidth a h+pathExpansionCount a h = a.r*a.d at hL
    omega
  exact ⟨ht,div_le_div_of_nonneg_right (by exact_mod_cast hQ) hr.le⟩

end Window.Location
