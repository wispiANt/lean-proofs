module

public import Joined.Location.InsertionApproximation
public import Joined.Location.LocationClippedValid

@[expose] public section

namespace Window.Location

open Filter Finset LastTools
open scoped Topology

/-- Symmetrizing the homogeneous deletion test retains its L¹ loss
against a cell-constant halfspace. The pullback of that halfspace
therefore approximates the original family test. -/
theorem location_pullback_fit {s : Sequence} (hs : s.Base) (ε : ℝ)
    (v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ)
    (hCell : ∀ᶠ i in atTop, ∀ x y,
      cellIndex (locationCellWidth (s.params i) ε) x =
        cellIndex (locationCellWidth (s.params i) ε) y → v i x = v i y)
    (hFit : Tendsto (fun i => expectation (slice ((s.params i).r*(s.params i).d) (s.params i).d)
      (fun X => |locationF0 s ε i X-halfspaceScore (v i) X|)) atTop (𝓝 0)) :
    Tendsto (fun i => expectation (slice (s.params i).n (s.params i).d)
      (fun X => |familyTest (s.family i) X-insertionTest (halfspaceScore (v i)) X|)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => by
    unfold expectation
    exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)) ?_ hFit
  filter_upwards [hCell] with i hi
  let a := s.params i
  let L := a.r*a.d
  let cell : Fin L → ℕ := cellIndex (locationCellWidth a ε)
  let f := familyTest (s.family i)
  let g : Test L := deletionTest a.d f
  let H (X : Row L) : Bool := decide (0 ≤ score (v i) X)
  have hd : a.d ≤ a.n := by have h : a.t+a.d ≤ a.n := (hs.1 i).1.2.2; omega
  have hn : a.n ≤ L := by
    have h := (hs.1 i).2.2.1
    change 0 ≤ (L:ℤ)-(a.n:ℤ) at h
    exact_mod_cast sub_nonneg.mp h
  have hf (X : Row a.n) (_ : X ∈ slice a.n a.d) : f X ∈ Set.Icc (0:ℝ) 1 := by
    classical
    unfold f familyTest
    split <;> norm_num
  have hg : ∀ X ∈ slice L a.d, 0 ≤ g X ∧ g X ≤ 1 := by
    intro X hX
    have hf' : ∀ Y ∈ slice a.n a.d, f Y ∈ Set.Icc (0:ℝ) 1 := hf
    have hw := deletion_test_shifted hd hn f (by
      constructor
      · exact hf'
      · intro Y hY u hu z hz huz
        by_cases hD : Y ∈ s.family i
        · have hShift := (hs.1 i).2.2.2.2.1
          have h' := hShift Y u z hD hu hz huz
          simp [f,familyTest,hD,h']
        · simp only [f,familyTest,hD,ite_false]
          split <;> norm_num)
    exact hw.1 X hX
  have hH (π : Equiv.Perm (Fin L)) (hπ : π ∈ cellPermutations cell) (X : Row L) :
      H (X.map π.toEmbedding) = H X := by
    have he : score (v i) (X.map π.toEmbedding) = score (v i) X := by
      unfold score
      rw [sum_map]
      exact sum_congr rfl fun x _ => hi _ _ ((mem_filter.mp hπ).2 x)
    unfold H
    rw [he]
  have hLoss := cell_average_binary_loss cell g hg (fun _ => 1) H (by simp) hH
  simp only [one_mul,H, decide_eq_true_eq] at hLoss
  have hBinary (X : Row L) (_ : X ∈ slice L a.d) :
      halfspaceScore (v i) X = 0 ∨ halfspaceScore (v i) X = 1 := by
    unfold halfspaceScore
    split <;> simp
  have h := insertion_approximation_from_deletion hd hn f (halfspaceScore (v i)) hf hBinary
  change expectation (slice a.n a.d) (fun X => |f X-insertionTest (halfspaceScore (v i)) X|) ≤
    expectation (slice L a.d) (fun X => |locationF0 s ε i X-halfspaceScore (v i) X|)
  exact h.trans_eq hLoss.symm

end Window.Location
