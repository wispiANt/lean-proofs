module

public import Joined.Location.CellAveraging
public import Joined.Location.CellPartition
public import Joined.Location.CellTest
public import Joined.Location.EmbeddingHalfspaces
public import Joined.Location.PrecisionCoefficients

@[expose] public section

namespace Window.Location

open Finset

noncomputable def cellAverageScore {L : ℕ} (cell : Fin L → ℕ) (v : Fin L → ℝ) (x : Fin L) : ℝ :=
  partMean (univ.filter fun y => cell y = cell x) v

theorem cell_average_score_invariant {L : ℕ} (cell : Fin L → ℕ) (v : Fin L → ℝ)
    (π : Equiv.Perm (Fin L)) (hπ : π ∈ cellPermutations cell) (x : Fin L) :
    cellAverageScore cell v (π x) = cellAverageScore cell v x := by
  unfold cellAverageScore
  rw [(mem_filter.mp hπ).2 x]

theorem cell_average_score_centered {L : ℕ} (cell : Fin L → ℕ) (v : Fin L → ℝ) :
    ∑ x, cellAverageScore cell v x = ∑ x, v x := by
  let R := (univ : Row L).image cell
  have hR : ∀ x ∈ (univ : Row L), cell x ∈ R :=
    fun x hx => mem_image.mpr ⟨x,hx,rfl⟩
  rw [← sum_fiberwise_of_maps_to hR (cellAverageScore cell v),
    ← sum_fiberwise_of_maps_to hR v]
  apply sum_congr rfl
  intro j _
  let I := (univ : Row L).filter (fun x => cell x = j)
  have he (x : Fin L) (hx : x ∈ I) : cellAverageScore cell v x = partMean I v := by
    unfold cellAverageScore
    rw [(mem_filter.mp hx).2]
  change ∑ x ∈ I, cellAverageScore cell v x = ∑ x ∈ I, v x
  rw [sum_congr rfl he,sum_partMean]

theorem cell_average_score_monotone {L : ℕ} (cell : Fin L → ℕ) (hc : Monotone cell)
    (v : Fin L → ℝ) (hv : Monotone v) : Monotone (cellAverageScore cell v) := by
  intro x y hxy
  rcases (hc hxy).eq_or_lt with h | h
  · rw [cellAverageScore,cellAverageScore,h]
  let I := (univ : Row L).filter (fun t => cell t = cell x)
  let J := (univ : Row L).filter (fun t => cell t = cell y)
  have hi : (0:ℝ) < I.card := by
    exact_mod_cast (show 0 < I.card from card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  have hj : (0:ℝ) < J.card := by
    exact_mod_cast (show 0 < J.card from card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  have hOrd (u : Fin L) (hu : u ∈ I) (t : Fin L) (ht : t ∈ J) : u ≤ t := by
    by_contra! hn
    have hh := hc hn.le
    rw [(mem_filter.mp hu).2,(mem_filter.mp ht).2] at hh
    exact (not_le_of_gt h) hh
  have hB (t : Fin L) (ht : t ∈ J) : partMean I v ≤ v t := by
    unfold partMean
    apply (div_le_iff₀ hi).mpr
    calc
      _ ≤ ∑ _ ∈ I, v t := sum_le_sum fun u hu => hv (hOrd u hu t ht)
      _ = _ := by simp [mul_comm]
  change partMean I v ≤ partMean J v
  unfold partMean
  apply (le_div_iff₀ hj).mpr
  calc
    _ = ∑ _ ∈ J, partMean I v := by simp [partMean,mul_comm]
    _ ≤ _ := sum_le_sum hB

theorem cell_average_halfspace_disagreement {L d : ℕ} (cell : Fin L → ℕ) (f : Test L)
    (hf : ∀ X ∈ slice L d, 0 ≤ f X ∧ f X ≤ 1) (v : Fin L → ℝ) :
    expectation (slice L d) (fun X => |cellAverageTest cell f X-halfspaceScore (cellAverageScore cell v) X|) ≤
      expectation (slice L d) (fun X => |f X-halfspaceScore v X|) +
      expectation (slice L d) (fun X => |halfspaceScore v X-halfspaceScore (cellAverageScore cell v) X|) := by
  let u := cellAverageScore cell v
  let H (X : Row L) : Bool := decide (0 ≤ score u X)
  have hi (π : Equiv.Perm (Fin L)) (hπ : π ∈ cellPermutations cell) (X : Row L) :
      H (X.map π.toEmbedding) = H X := by
    unfold H score
    rw [sum_map]
    have h : (∑ x ∈ X, u (π x)) = ∑ x ∈ X, u x :=
      sum_congr rfl fun x _ => cell_average_score_invariant cell v π hπ x
    simp only [Equiv.toEmbedding_apply,h]
  have he (X : Row L) : (if H X then (1:ℝ) else 0) = halfspaceScore u X := by
    simp [H,halfspaceScore]
  have h := cell_average_binary_loss cell f hf (fun _ => 1) H (by simp) hi
  simp only [one_mul,he] at h
  change expectation (slice L d) (fun X => |cellAverageTest cell f X-halfspaceScore u X|) ≤ _
  rw [h]
  unfold expectation
  rw [← add_div,← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun X _ => abs_sub_le _ (halfspaceScore v X) _) (by positivity)

/-- Ordered cell averaging changes a monotone score only by its
within-cell oscillations. The concrete partition bounds the sum
by the largest cell size times the squared full range. -/
theorem cell_average_score_error {L q : ℕ} (hq : 0 < q) (hqL : q ≤ L)
    (v : Fin L → ℝ) (hv : Monotone v) (A : ℝ) (hA : 0 ≤ A)
    (hV : ∀ x, |v x| ≤ A) :
    (∑ x, (v x-cellAverageScore (cellIndex q) v x)^2) ≤ (2*(q:ℝ))*(2*A)^2 := by
  let I (j : ℕ) := (univ : Row L).filter (fun x => cellIndex q x = j)
  let n := L/q
  have hL : 0 < L := hq.trans_le hqL
  let lo (j : ℕ) : Fin L := ⟨min (cellBoundary L q j) (L-1),(min_le_right _ _).trans_lt (by omega)⟩
  let hi (j : ℕ) : Fin L := ⟨cellBoundary L q (j+1)-1,by
    have h := cell_boundary_le_length L q (j+1)
    omega⟩
  have hI (j : ℕ) (hj : j < n) (x : Fin L) (hx : x ∈ I j) : lo j ≤ x ∧ x ≤ hi j := by
    obtain ⟨hl,hh⟩ := (cell_index_interval hq hj x).1 (mem_filter.mp hx).2
    refine ⟨(min_le_left _ _).trans hl,?_⟩
    change x.val ≤ cellBoundary L q (j+1)-1
    omega
  have hs (j : ℕ) (hj : j < n) : lo j ≤ hi j := by
    have := (cell_boundary_span hq hj).1
    change min (cellBoundary L q j) (L-1) ≤ cellBoundary L q (j+1)-1
    omega
  have hOrd (j : ℕ) (_ : j+1 < n) : hi j ≤ lo (j+1) := by
    change cellBoundary L q (j+1)-1 ≤ min (cellBoundary L q (j+1)) (L-1)
    have h := cell_boundary_le_length L q (j+1)
    omega
  have hCount (j : ℕ) (hj : j < n) : ((I j).card:ℝ) ≤ 2*(q:ℝ) := by
    unfold I
    rw [cell_fiber_card hq hj]
    exact_mod_cast (cell_boundary_span hq hj).2.le
  have h := _root_.Location.ordered_cell_average_error n I v (fun j => v (lo j)) (fun j => v (hi j))
    A (2*(q:ℝ)) hA (by positivity) hCount
    (fun j _ => (abs_le.mp (hV (lo j))).1) (fun j _ => (abs_le.mp (hV (hi j))).2)
    (fun j hj => hv (hs j hj)) (fun j hj => hv (hOrd j hj))
    (fun j hj x hx => ⟨hv (hI j hj x hx).1,hv (hI j hj x hx).2⟩)
  have hR : ∀ x ∈ (univ : Row L), cellIndex q x ∈ range n :=
    fun x _ => mem_range.mpr (cell_index_lt hq hqL x)
  rw [← sum_fiberwise_of_maps_to hR]
  refine le_trans ?_ h
  apply le_of_eq
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro x hx
  unfold cellAverageScore
  rw [(mem_filter.mp hx).2]
  rfl


end Window.Location
