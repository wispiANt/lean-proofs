module

public import FixedProof.Scores.Bridge
public import FixedProof.Greedy.Defs

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last

variable {r n t u d m K B L : ℕ}

/-- The two-side version of a rank-dependent test, with the dummy lower ranks included. -/
def Test.onOrders (f : Test n m d K B L) (j : ℤ) (X Y : Finset (Fin n)) : Prop :=
  j ≤ -(B : ℤ) ∨ j ≤ L ∧ X ⊆ IU n m ∧ Y ⊆ OV n m ∧
    (X.card : ℤ) = K + j ∧ (Y.card : ℤ) = (d : ℤ) - K - j ∧ f.acc j (X ∪ Y)

theorem Test.onOrders_nest (f : Test n m d K B L) : Nest (OV n m) B L f.onOrders := by
  constructor
  · intro j X Y x y hx hy hyn h
    by_cases hbot : j - 1 ≤ -(B : ℤ)
    · exact .inl hbot
    · rcases h with hj | ⟨hj, hX, hY, cX, cY, hacc⟩
      · exact (hbot (by omega)).elim
      have hd : Disjoint X Y := disjoint_left.mpr fun z hz hz' => (mem_compl.mp (hY hz')) (hX hz)
      have hsplit : (X ∪ Y) ∩ inside n m = X := by
        ext z
        constructor
        · simp only [mem_inter, mem_union]
          rintro ⟨h | h, h'⟩
          · exact h
          · exact ((mem_compl.mp (hY h)) h').elim
        · exact fun h => mem_inter.mpr ⟨mem_union_left _ h, hX h⟩
      have hc : (X ∪ Y).card = d := by
        have he : ((X ∪ Y).card : ℤ) = d := by rw [card_union_of_disjoint hd]; push_cast; omega
        exact_mod_cast he
      have hyx : y ∉ X := fun hy' => (mem_compl.mp hy) (hX hy')
      have hxy : x ∉ Y := fun hx' => disjoint_left.mp hd hx hx'
      have hstep := f.step j (X ∪ Y) x y (by omega) hj hc (by rw [hsplit]; exact cX)
        hacc (mem_union_left _ hx) (mem_IU.mp (hX hx))
        (by simp [hyx, hyn]) (mem_OV.mp hy)
      have eq : insert y ((X ∪ Y).erase x) = X.erase x ∪ insert y Y := by
        ext z
        simp only [mem_insert, mem_erase, mem_union]
        by_cases hz : z = x
        · subst z; simp [hxy]
        · simp [hz]; tauto
      rw [eq] at hstep
      refine .inr ⟨by omega, (erase_subset _ _).trans hX, insert_subset hy hY, ?_, ?_, hstep⟩
      · have hx0 : 1 ≤ X.card := card_pos.mpr ⟨x, hx⟩
        rw [card_erase_of_mem hx, Nat.cast_sub hx0, Nat.cast_one, cX]
        ring
      · rw [card_insert_of_notMem hyn, Nat.cast_add, Nat.cast_one, cY]
        ring
  · exact fun _ _ _ h => .inl h
  · intro j X Y hj h
    rcases h with h | h
    · omega
    · exact (not_le_of_gt hj) h.1

end Last
