module

public import Joined.Location.LocationAuxiliaryMean
public import Joined.Location.PrecisionDominance

@[expose] public section

namespace Window.Location

open Filter Finset LastTools
open scoped Topology

/-- Cell symmetrization commutes with a weighted sign loss and a
score tail when the coefficient vector is cell-constant. -/
theorem cell_average_score_losses {L d : ℕ} (cell : Fin L → ℕ) (v : Fin L → ℝ)
    (hv : ∀ x y, cell x = cell y → v x = v y) (f : Test L)
    (hf : ∀ X ∈ slice L d, f X ∈ Set.Icc (0:ℝ) 1) (δ : ℝ) :
    expectation (slice L d) (fun X => |cellAverageTest cell f X-halfspaceScore v X| *min 1 |score v X|) =
      expectation (slice L d) (fun X => |f X-halfspaceScore v X| *min 1 |score v X|) ∧
    expectation (slice L d) (fun X => if score v X < -δ then cellAverageTest cell f X else 0) =
      expectation (slice L d) (fun X => if score v X < -δ then f X else 0) := by
  have hInv (π : Equiv.Perm (Fin L)) (hπ : π ∈ cellPermutations cell) (X : Row L) :
      score v (X.map π.toEmbedding) = score v X := by
    unfold score
    rw [sum_map]
    exact sum_congr rfl fun x _ => hv _ _ ((mem_filter.mp hπ).2 x)
  have hw (π : Equiv.Perm (Fin L)) (hπ : π ∈ cellPermutations cell) (X : Row L) :
      min 1 |score v (X.map π.toEmbedding)| = min 1 |score v X| := by rw [hInv π hπ X]
  have hH (π : Equiv.Perm (Fin L)) (hπ : π ∈ cellPermutations cell) (X : Row L) :
      decide (0 ≤ score v (X.map π.toEmbedding)) = decide (0 ≤ score v X) := by rw [hInv π hπ X]
  constructor
  · have h := cell_average_binary_loss cell f hf (fun X => min 1 |score v X|)
      (fun X => decide (0 ≤ score v X)) hw hH
    simpa only [decide_eq_true_eq,halfspaceScore,mul_comm (min 1 |score v _|)] using h
  · let a (X : Row L) : ℝ := if score v X < -δ then 1 else 0
    have h := cell_average_integrate (d := d) cell f a (fun _ => 0)
      (fun π hπ X => by unfold a; rw [hInv π hπ X])
    simpa only [a,ite_mul,one_mul,zero_mul,add_zero,smean_eq,expectation,slice,card_powersetCard] using h

/-- A lower mean for the auxiliary kernel at any scale controlling
the intrinsic budget gives the two precision estimates at that scale. -/
theorem location_precision_H_bounds (H : Stmt_H) {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i))) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K)
    (v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ)
    (hCell : ∀ᶠ i in atTop, ∀ x y, cellIndex (locationCellWidth (s.params i) ε) x =
      cellIndex (locationCellWidth (s.params i) ε) y → v i x = v i y)
    (hS : (locationClipped hs ε v).Valid ε) (Q : ℕ → ℝ)
    (hQ : ∀ᶠ i in atTop, 0 < Q i)
    (hBudget : BigO (locationClipped hs ε v).budget Q)
    (hMean : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, let a := s.params i
      1/2-C*Q i ≤ expectation (slice (a.r*a.d) a.d) (locationAuxiliaryTest s ε (K i) i)) :
    let G i := locationAuxiliaryTest s ε (K i) i
    let S := locationClipped hs ε v
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      S.average i (fun X => |G i X-S.threshold i X| *min 1 |S.V i X|) ≤ C*Q i) ∧
    ∀ δ : ℝ, 0 < δ → LittleO (fun i => S.average i (fun X => if S.V i X < -δ then G i X else 0)) Q := by
  intro G S
  let F i := cellAverageTest (cellIndex (locationCellWidth (s.params i) ε)) (G i)
  have hg := location_auxiliary_kernel_properties hs hCase hf ε hε hε₁ hLoc
  have hDom : ∀ᶠ i in atTop, (∀ X ∈ slice (S.N i) (S.d i), F i X ≤ S.test i X) ∧
      S.average i (F i) = S.average i (G i) := by
    filter_upwards [hg] with i hi
    refine ⟨?_,cell_average_mean _ _ _⟩
    intro X hX
    unfold F
    change cellAverageTest (cellIndex (locationCellWidth (s.params i) ε)) (G i) X ≤ locationG0 s hs ε i X
    unfold locationG0
    exact cell_average_test_mono _ _ _ (fun Y hY => (hi.1 Y hY).2) X hX
  obtain ⟨D,hD,hMean⟩ := hMean
  have hMean' : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, -(C*|Q i|) ≤ S.mu i := by
    refine ⟨D,hD,?_⟩
    filter_upwards [hMean,hDom,hQ] with i hM hD hQ
    have h := div_le_div_of_nonneg_right (sum_le_sum hD.1)
      (Nat.cast_nonneg (α := ℝ) (slice (S.N i) (S.d i)).card)
    change S.average i (F i) ≤ S.average i (S.test i) at h
    rw [hD.2] at h
    rw [abs_of_pos hQ]
    change -(D*Q i) ≤ S.average i (S.test i)-1/(1+1)
    change 1/2-D*Q i ≤ S.average i (G i) at hM
    linarith only [h,hM]
  obtain ⟨hDisc,_,_,hTail⟩ := homogeneous_bounds_of_scale H hε S hS Q hBudget hMean'
  have hCell' : ∀ᶠ i in atTop, ∀ x y, cellIndex (locationCellWidth (s.params i) ε) x =
      cellIndex (locationCellWidth (s.params i) ε) y → S.coeff i x = S.coeff i y := by
    filter_upwards [hCell] with i hi x y he
    have h := hi x y he
    change √(((S.N i-1:ℕ):ℝ)/(S.N i:ℝ))*v i x = √(((S.N i-1:ℕ):ℝ)/(S.N i:ℝ))*v i y
    rw [h]
  obtain ⟨C,hC,hU⟩ := hDisc
  constructor
  · refine ⟨2*C+D,by positivity,?_⟩
    filter_upwards [hg,hDom,hCell',hU,hMean,hQ] with i hg hDom hCell hU hL hq
    have h := (dominated_precision_estimates (slice (S.N i) (S.d i)) (F i) (S.test i) (S.V i) hDom.1 0).1
    change S.average i (fun X => |F i X-S.threshold i X| *min 1 |S.V i X|) ≤
      S.discrepancy i+(S.average i (S.test i)-S.average i (F i)) at h
    have he := (cell_average_score_losses _ (S.coeff i) hCell (G i) hg.2.1 0).1
    change S.average i (fun X => |F i X-S.threshold i X| *min 1 |S.V i X|) =
      S.average i (fun X => |G i X-S.threshold i X| *min 1 |S.V i X|) at he
    rw [he,hDom.2] at h
    have hM := (le_abs_self _).trans hU
    rw [abs_of_pos hq] at hM
    have hG : 1/2-D*Q i ≤ S.average i (G i) := hL
    have hMu : S.average i (S.test i)-1/2 = S.mu i := by unfold HomogeneousSequence.mu; norm_num
    nlinarith only [h,hM,hG,hMu,le_abs_self (S.mu i),mul_nonneg hC.le hq.le]
  · intro δ hδ e he
    filter_upwards [hg,hDom,hCell',hTail δ hδ e he] with i hg hDom hCell hp
    have h := (dominated_precision_estimates (slice (S.N i) (S.d i)) (F i) (S.test i) (S.V i) hDom.1 δ).2
    change S.average i (fun X => if S.V i X < -δ then F i X else 0) ≤ S.tail δ i at h
    have heq := (cell_average_score_losses _ (S.coeff i) hCell (G i) hg.2.1 δ).2
    change S.average i (fun X => if S.V i X < -δ then F i X else 0) =
      S.average i (fun X => if S.V i X < -δ then G i X else 0) at heq
    rw [heq] at h
    rw [abs_of_nonneg (by
      unfold HomogeneousSequence.average expectation
      exact div_nonneg (sum_nonneg fun X hX => by split; exact (hg.1 X hX).1; exact le_rfl)
        (Nat.cast_nonneg _))]
    exact h.trans ((le_abs_self _).trans hp)

end Window.Location
