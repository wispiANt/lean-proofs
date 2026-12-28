module

public import Joined.Location.CellPartition
public import Joined.Window.Basic

@[expose] public section

namespace Window.Location

open Finset

/-- The first and last cells are the two end intervals of the
rounded partition. -/
theorem extreme_cells_are_intervals {L q : ℕ} (hq : 0 < q) (hqL : q ≤ L) :
    let n := L/q
    let a := cellBoundary L q 1
    let b := cellBoundary L q (n-1)
    ((univ : Row L).filter (fun x => cellIndex q x = 0)) = initialSegment L a ∧
    ((univ : Row L).filter (fun x => cellIndex q x = n-1)) = (initialSegment L b)ᶜ := by
  intro n a b
  have hn : 0 < n := Nat.div_pos hqL hq
  have hz : cellBoundary L q 0 = 0 := by unfold cellBoundary; simp [hn,n]
  have hL : cellBoundary L q (n-1+1) = L := by
    unfold cellBoundary
    have he : n-1+1 = n := by omega
    rw [he]
    exact ite_eq_right (by unfold n; omega)
  constructor
  · ext x
    simp only [mem_filter,mem_univ,true_and,mem_initialSegment,cell_index_interval hq hn x,hz]
    simp [a,b]
  · ext x
    have h : n-1 < L/q := by change n-1 < n; omega
    simp only [mem_filter,mem_univ,true_and,mem_compl,mem_initialSegment,cell_index_interval hq h x,hL]
    exact ⟨fun hh => not_lt_of_ge hh.1,fun hh => ⟨le_of_not_gt hh,x.isLt⟩⟩

/-- An end-cell regression value equals the average over that cell. -/
theorem cell_constant_average {L : ℕ} (I : Row L) (v : Fin L → ℝ)
    (x : Fin L) (hx : x ∈ I) (h : ∀ y ∈ I, v y = v x) :
    (∑ y ∈ I,v y)/(I.card:ℝ) = v x := by
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,mul_div_cancel_left₀]
  exact_mod_cast (card_pos.mpr ⟨x,hx⟩).ne'

end Window.Location
