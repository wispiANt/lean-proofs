module

public import FK.Bound
public import FK.Threshold
public import FK.H

@[expose] public section

open Finset
namespace FK

variable {n k : ℕ}

theorem attained (hk : 2 ≤ k) (hn : 3*k ≤ n) :
    ∃ F : Finset (Finset (Fin n)), Admissible k F ∧ F.card = bound n k := by
  unfold bound
  rcases le_total ((Icc 2 k).sup fun i => (A n k i).card) (hmSize n k) with h|h
  · rw [max_eq_left h]
    obtain ⟨a,b,B,ha,hc⟩ := exists_hm hk hn
    exact ⟨_,ha,hc⟩
  · rw [max_eq_right h]
    obtain ⟨i,hi,he⟩ := exists_mem_eq_sup (Icc 2 k) ⟨k,mem_Icc.mpr ⟨hk,le_rfl⟩⟩
      (fun i => (A n k i).card)
    obtain ⟨hil,hiu⟩ := mem_Icc.mp hi
    exact ⟨A n k i,threshold_admissible hn hil hiu (card_block (by omega)),he.symm⟩

theorem diagonal_greatest (hk : 2 ≤ k) (hn : n = 3*k) :
    IsGreatest {b : ℕ | ∃ F : Finset (Finset (Fin n)), Admissible k F ∧ F.card = b}
      (bound n k) := by
  refine ⟨attained hk hn.ge, ?_⟩
  rintro _ ⟨F,h,rfl⟩
  exact diagonal hk hn h

end FK
