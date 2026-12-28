module

public import Joined.Location.EndTestConstruction
public import Joined.Location.OperationPath

@[expose] public section

namespace Window.Location

open Finset

/-- Every output of a path of positive kernels lies below the capped
placement with the sum of the per-step rightward displacement budgets. -/
theorem operation_path_capped {N h : ℕ → ℕ} {d : ℕ} (hd : d ≤ N 0)
    (op : (j : ℕ) → Test (N j) → Test (N (j+1))) (f : Test (N 0))
    (hf : ShiftedTest (d := d) f)
    (hStep : ∀ (j : ℕ) (g : Test (N j)) (X : Row (N (j+1))) (hX : X.card = d)
      (B : ℝ), (∀ (Y : Row (N j)) (hY : Y.card = d),
        (∀ k : Fin d, (Y.orderEmbOfFin hY k).val ≤ (X.orderEmbOfFin hX k).val+h j) → g Y ≤ B) →
        op j g X ≤ B) :
    ∀ (j : ℕ) (X : Row (N j)) (hX : X.card = d),
      _root_.Location.operationPath op f j X ≤
        f (cappedPlacementRow hd (∑ k ∈ range j,h k) X hX) := by
  intro j
  induction j with
  | zero =>
    intro X hX
    let x := X.orderEmbOfFin hX
    have hh := capped_end_test_dominates hd 0 x x.strictMono x x.strictMono (by simp) f hf
    rw [show univ.image x = X from image_orderEmbOfFin_univ _ _] at hh
    rw [sum_range_zero]
    exact hh
  | succ j ih =>
    intro X hX
    let H := ∑ k ∈ range j,h k
    let x := X.orderEmbOfFin hX
    change op j (_root_.Location.operationPath op f j) X ≤
      f (cappedPlacementRow hd (∑ k ∈ range (j+1),h k) X hX)
    apply hStep j (_root_.Location.operationPath op f j) X hX
    intro Y hY hMove
    let y := Y.orderEmbOfFin hY
    let z := capped_end_placement hd H y
    refine (ih Y hY).trans ?_
    rw [sum_range_succ]
    unfold cappedPlacementRow
    refine capped_end_test_dominates hd (H+h j) x x.strictMono z
      (capped_end_placement_strictMono hd H y y.strictMono) ?_ f hf
    intro i
    have hz : (z i).val ≤ (y i).val+H := min_le_left _ _
    have hiy : (y i).val ≤ (x i).val+h j := hMove i
    exact hz.trans (by omega)

end Window.Location
