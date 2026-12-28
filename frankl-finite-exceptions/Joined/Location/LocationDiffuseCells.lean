module

public import Joined.Location.CellDiffuse
public import Joined.Location.DeletionShifted
public import Joined.Location.LocationDiffuseTransfer

@[expose] public section

namespace Window.Location

open Finset Filter
open scoped Topology

/-- The actual cell-symmetrized deletion test has a centered, monotone
cell score with unit limiting energy and vanishing sign discrepancy. -/
theorem location_diffuse_cells {s : Sequence} (hs : s.Base)
    {f : (i : ℕ) → Test (s.params i).n} (hf : DiffuseClose s f)
    (q : ℕ → ℕ) (hq : ∀ᶠ i in atTop, 0 < q i ∧ q i ≤ (s.params i).r) :
    let L i := (s.params i).r*(s.params i).d
    ∃ v : (i : ℕ) → Fin (L i) → ℝ,
      (∀ᶠ i in atTop, Monotone (v i) ∧ (∑ j, v i j) = 0 ∧
        ∀ x y, cellIndex (q i) x = cellIndex (q i) y → v i x = v i y) ∧
      Tendsto (fun i => (∑ j, (v i j)^2)/(s.params i).r) atTop (𝓝 1) ∧
      Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0) ∧
      Tendsto (fun i => expectation (slice (L i) (s.params i).d)
        (fun X => |cellAverageTest (cellIndex (q i)) (deletionTest (s.params i).d (f i)) X-
          halfspaceScore (v i) X|)) atTop (𝓝 0) := by
  intro L
  obtain ⟨v,hv,hNorm,hMax,hFit⟩ := location_diffuse_deletion hs hf
  let u i := cellAverageScore (cellIndex (q i)) (v i)
  let r i := (s.params i).r
  let d i := (s.params i).d
  let F (i : ℕ) : Test (L i) := deletionTest (d i) (f i)
  let B i := maxAbs (v i)
  have hData (i : ℕ) : 2 ≤ r i ∧ 0 < d i ∧
      ∀ X ∈ slice (L i) (d i), 0 ≤ F i X ∧ F i X ≤ 1 := by
    have h := (hs.1 i).1
    have hR : 2 ≤ r i := (by decide : 2 ≤ 3).trans h.1
    have hdn : d i ≤ (s.params i).n := by have := h.2.2; unfold d; omega
    have hnL : (s.params i).n ≤ L i := by
      have hu := (hs.1 i).2.2.1
      change 0 ≤ (L i:ℤ)-((s.params i).n:ℤ) at hu
      exact_mod_cast sub_nonneg.mp hu
    have hdp : 0 < d i := by
      by_contra! hz
      have h₀ : d i = 0 := by omega
      have hL₀ : L i = 0 := by change r i*d i = 0; simp [h₀]
      have := h.2.1
      have := h.2.2
      omega
    exact ⟨hR,hdp,(deletion_test_shifted hdn hnL (f i) (hf.1 i)).1⟩
  have hB₀ (i : ℕ) : 0 ≤ B i := by unfold B maxAbs; positivity
  have hV (i : ℕ) (x : Fin (L i)) : |v i x| ≤ B i := by
    have hSup : (|v i x|).toNNReal ≤ univ.sup (fun y => (|v i y|).toNNReal) :=
      le_sup (f := fun y => (|v i y|).toNNReal) (mem_univ x)
    simpa only [B,maxAbs,Real.coe_toNNReal _ (abs_nonneg _)] using NNReal.coe_le_coe.mpr hSup
  have hCell := diffuse_cell_average_limit (r := r) (d := d) (q := q) v F B hMax
    (by filter_upwards [hq,hv] with i hi vi
        exact ⟨(hData i).1,(hData i).2.1,hi.1,hi.2,vi.1,vi.2,hB₀ i,hV i,(hData i).2.2⟩)
    hNorm hFit
  refine ⟨u,?_,hCell.1,?_,hCell.2⟩
  · filter_upwards [hv] with i hi
    refine ⟨cell_average_score_monotone _ (cell_index_monotone _) _ hi.1,
      (cell_average_score_centered _ _).trans hi.2,?_⟩
    intro x y he
    unfold u cellAverageScore
    rw [he]
  · refine tendsto_const_nhds.squeeze hMax (fun i => by unfold maxAbs; positivity) ?_
    intro i
    have hSup : (univ.sup (fun x => Real.toNNReal |u i x|)) ≤
        (univ.sup (fun x => Real.toNNReal |v i x|)) := by
      apply Finset.sup_le
      intro x _
      have hx := cell_score_max_bound (cellIndex (q i)) (v i) (B i) (hB₀ i) (hV i) x
      simpa only [u,B,maxAbs,Real.toNNReal_coe] using Real.toNNReal_mono hx
    exact NNReal.coe_le_coe.mpr hSup

end Window.Location
