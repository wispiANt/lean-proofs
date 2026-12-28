module

public import Joined.Location.CellRegression
public import Joined.Location.LocationDiffuseCells
public import Joined.Location.LocationEndTests
public import Joined.Location.RegressionHalfspace

@[expose] public section

namespace Window.Location

open Finset Filter LastTools
open scoped Topology

/-- The regression direction of the actual (F₀) used in the first clip. -/
noncomputable def locationRegression (s : Sequence) (ε : ℝ) (i : ℕ) :
    Fin ((s.params i).r*(s.params i).d) → ℝ :=
  _root_.Location.regressionCoeff univ (s.params i).d (locationF0 s ε i)

theorem location_cell_variance_mass {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000) :
    ∀ᶠ i in atTop, let a := s.params i
      let L := a.r*a.d
      let q := locationCellWidth a ε
      ∀ x : Fin L, ε/8 ≤ vfac (univ : Row L) a.d*
        (((univ : Row L).filter fun y => cellIndex q y = cellIndex q x).card:ℝ) := by
  have hV := homogeneous_variance_factor_limit hs.2.1 (parameter_growth hs).2
  filter_upwards [location_end_cells_geometry hs hCase ε hε hε₁,
    hV.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ)<1))] with i hi hF
  let a := s.params i
  let q := locationCellWidth a ε
  let L := a.r*a.d
  let V := vfac (univ : Row L) a.d
  have hR : (0:ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
  have hF' : (1/2:ℝ) < (a.r:ℝ)*V := hF
  have hV₀ : 0 ≤ V := by
    by_contra! h
    linarith only [hF',mul_nonpos_of_nonneg_of_nonpos hR.le h.le]
  change ∀ x : Fin L, ε/8 ≤ V*(((univ : Row L).filter fun y => cellIndex q y = cellIndex q x).card:ℝ)
  intro x
  have h := mul_le_mul_of_nonneg_left (hi.2.2.2.2.2 x).1 hV₀
  nlinarith only [h,mul_le_mul_of_nonneg_left hF'.le hε.le]

/-- The regression itself is diffuse, asymptotically unit, and its sign
approximates the cell-symmetrized deletion test. -/
theorem location_regression_data {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i))) (ε : ℝ) (hε : 0 < ε)
    (hε₁ : ε ≤ 1/1000) :
    let L i := (s.params i).r*(s.params i).d
    let b i := locationRegression s ε i
    (∀ᶠ i in atTop, Monotone (b i) ∧ (∑ x, b i x) = 0 ∧
      ∀ x y, cellIndex (locationCellWidth (s.params i) ε) x =
        cellIndex (locationCellWidth (s.params i) ε) y → b i x = b i y) ∧
    Tendsto (fun i => (∑ x, (b i x)^2)/(s.params i).r) atTop (𝓝 1) ∧
    Tendsto (fun i => maxAbs (b i)) atTop (𝓝 0) ∧
    Tendsto (fun i => expectation (slice (L i) (s.params i).d)
      (fun X => |locationF0 s ε i X-halfspaceScore (b i) X|)) atTop (𝓝 0) := by
  intro L b
  let r i := (s.params i).r
  let d i := (s.params i).d
  let q i := locationCellWidth (s.params i) ε
  let f (i : ℕ) : Test (L i) := deletionTest (d i) (familyTest (s.family i))
  let g i := locationF0 s ε i
  have hGeo := location_end_cells_geometry hs hCase ε hε hε₁
  have hg := location_end_tests_valid hs hCase hf ε hε hε₁
  have hd := (parameter_growth hs).2
  have hr := hs.2.1
  obtain ⟨v,hv,hNorm,hMax,hFit⟩ := location_diffuse_cells hs hf q
    (hGeo.mono fun i hi => ⟨hi.1,hi.2.1⟩)
  have hData : ∀ᶠ i in atTop, (∑ x, v i x) = 0 ∧
      ∀ X ∈ slice (L i) (d i), g i X ∈ Set.Icc 0 1 := by
    filter_upwards [hv,hg] with i hi hgi
    exact ⟨hi.2.1,hgi.1.1⟩
  obtain ⟨hB,hFitB⟩ := regression_halfspace_limit hr hd v g hData hNorm hMax hFit
  refine ⟨?_,hB,?_,hFitB⟩
  · filter_upwards [hg,hd.eventually_gt_atTop 0,hr.eventually_ge_atTop 2] with i hgi hDi hRi
    have hD : d i < (univ : Row (L i)).card := by
      simp only [card_univ,Fintype.card_fin,L]
      have h := Nat.mul_le_mul_right (d i) (show 2 ≤ r i from hRi)
      have hd0 : 0 < d i := hDi
      exact (show d i < 2*d i by omega).trans_le h
    exact ⟨fun x y hxy => shifted_regression_monotone univ (g i) hgi.1 x y
        (mem_univ _) (mem_univ _) hxy,
      _root_.Location.regression_coeff_centered univ (d i) hDi hD (g i),
      cell_test_regression_constant (cellIndex (q i)) (f i)⟩
  · have hC := location_cell_variance_mass hs hCase ε hε hε₁
    exact cell_regression_max_limit hr hd (fun i => cellIndex (q i)) v f (ε/8) (by positivity)
      (by filter_upwards [hC,hv] with i hi hvi; exact ⟨hi,hvi.2.2⟩)
      hData hNorm hMax hFit

end Window.Location
