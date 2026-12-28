module

public import Mathlib.Tactic
public import Joined.Window.Basic

@[expose] public section

namespace Window.Location

open Finset

/-- Use consecutive cells of width q, combining the remaining labels
with the last full cell. -/
def cellIndex {L : ℕ} (q : ℕ) (i : Fin L) : ℕ := min (i.val/q) (L/q-1)

def cellBoundary (L q j : ℕ) : ℕ := if j < L/q then j*q else L

theorem cell_index_monotone {L : ℕ} (q : ℕ) :
    Monotone (cellIndex (L := L) q) := fun _ _ h => min_le_min_right _ (Nat.div_le_div_right h)

theorem cell_index_lt {L q : ℕ} (hq : 0 < q) (hqL : q ≤ L) (i : Fin L) :
    cellIndex q i < L/q := by
  have h := Nat.div_pos hqL hq
  exact (min_le_right _ _).trans_lt (by omega)

theorem cell_index_interval {L q j : ℕ} (hq : 0 < q) (hj : j < L/q) (i : Fin L) :
    cellIndex q i = j ↔ cellBoundary L q j ≤ i.val ∧ i.val < cellBoundary L q (j+1) := by
  have hm := Nat.div_add_mod L q
  have hr := Nat.mod_lt L hq
  have hI := i.isLt
  unfold cellIndex cellBoundary
  rw [ite_eq_left hj]
  by_cases h : j+1 < L/q
  · rw [ite_eq_left h]
    have hEq : min (i.val/q) (L/q-1) = j ↔ i.val/q = j := by omega
    rw [hEq,le_antisymm_iff]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨(Nat.le_div_iff_mul_le hq).mp h₂,
        (Nat.div_lt_iff_lt_mul hq).mp (by omega)⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨by have hh := (Nat.div_lt_iff_lt_mul hq).mpr h₂; omega,
        (Nat.le_div_iff_mul_le hq).mpr h₁⟩
  · rw [ite_eq_right h]
    have ht : j = L/q-1 := by omega
    simp only [hI,and_true]
    rw [ht, min_eq_right_iff, Nat.le_div_iff_mul_le hq]

theorem cell_boundary_le_length (L q j : ℕ) : cellBoundary L q j ≤ L := by
  unfold cellBoundary
  split
  · exact (Nat.mul_le_mul_right q (by assumption : j < L/q).le).trans (Nat.div_mul_le_self L q)
  · exact le_rfl

theorem cell_boundary_span {L q j : ℕ} (hq : 0 < q) (hj : j < L/q) :
    q ≤ cellBoundary L q (j+1)-cellBoundary L q j ∧
      cellBoundary L q (j+1)-cellBoundary L q j < 2*q := by
  unfold cellBoundary
  rw [ite_eq_left hj]
  by_cases h : j+1 < L/q
  · rw [ite_eq_left h,Nat.add_mul,Nat.one_mul,Nat.add_sub_cancel_left]
    omega
  · rw [ite_eq_right h]
    have hh : j+1 = L/q := by omega
    have he := Nat.div_add_mod L q
    rw [← hh,Nat.mul_add,Nat.mul_one,mul_comm q j] at he
    have hr := Nat.mod_lt L hq
    omega

theorem cell_fiber_card {L q j : ℕ} (hq : 0 < q) (hj : j < L/q) :
    ((univ : Row L).filter fun i => cellIndex q i = j).card =
      cellBoundary L q (j+1)-cellBoundary L q j := by
  let a := cellBoundary L q j
  let b := cellBoundary L q (j+1)
  have he : (univ : Row L).filter (fun i => cellIndex q i = j) =
      initialSegment L b \ initialSegment L a := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_sdiff,mem_initialSegment,not_lt]
    exact (cell_index_interval hq hj i).trans and_comm
  have hab : a ≤ b := by
    have := (cell_boundary_span hq hj).1
    omega
  rw [he,card_sdiff_of_subset (fun i hi => mem_initialSegment.mpr
    ((mem_initialSegment.mp hi).trans_le hab)),
    card_initialSegment (cell_boundary_le_length L q _),
    card_initialSegment (cell_boundary_le_length L q _)]

theorem cell_index_fiber_bounds {L q : ℕ} (hq : 0 < q) (hqL : q ≤ L) (i : Fin L) :
    q ≤ ((univ : Row L).filter fun x => cellIndex q x = cellIndex q i).card ∧
      ((univ : Row L).filter fun x => cellIndex q x = cellIndex q i).card < 2*q := by
  have h := cell_index_lt hq hqL i
  rw [cell_fiber_card hq h]
  exact cell_boundary_span hq h

/-- The left boundary of the cell containing a cut inside the population
is at most two cell widths away from that cut. -/
theorem cut_at_cell_boundary {L q b : ℕ} (hq : 0 < q) (hqL : q ≤ L) (hb : b < L) :
    ∃ v ≤ b, b-v < 2*q ∧ ∀ π : Equiv.Perm (Fin L),
      (∀ x, cellIndex q (π x) = cellIndex q x) →
        ∀ x, (π x).val < v ↔ x.val < v := by
  let i : Fin L := ⟨b,hb⟩
  let j := cellIndex q i
  have hj := cell_index_lt hq hqL i
  let v := cellBoundary L q j
  have hv := (cell_index_interval hq hj i).1 rfl
  have hspan := (cell_boundary_span hq hj).2
  change cellBoundary L q (j+1)-cellBoundary L q j < 2*q at hspan
  change cellBoundary L q j ≤ b ∧ b < cellBoundary L q (j+1) at hv
  refine ⟨v,hv.1,by change b-cellBoundary L q j < 2*q; omega,?_⟩
  intro π hπ x
  rw [show v = j*q by exact ite_eq_left hj]
  have h (z : Fin L) : z.val < j*q ↔ cellIndex q z < j := by
    rw [← Nat.div_lt_iff_lt_mul hq]
    unfold cellIndex
    omega
  rw [h, h, hπ]

end Window.Location
