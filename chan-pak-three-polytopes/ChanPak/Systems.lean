module

public import ChanPak.SystemsSpan
public import ChanPak.SystemsTU

@[expose] public section


/-! The three systems at the scales required by the Chan–Pak reduction. -/
open Set
open scoped Classical
namespace ChanPak
open Systems

theorem geometric (P Q : Marked) (m : ℕ) (hm : 2 ≤ m) (hp : size P = m) (hq : size Q = m) :
    Geometric P Q m := by
  have hcard := card_idx P Q m hm hp hq
  refine ⟨?_, ?_, ?_, unequal_AB P Q (hp.symm ▸ hm), unequal_flat P Q (by norm_num) zero_le_one,
    unequal_flat P Q zero_le_one (by norm_num), ?_, ?_, ?_, ?_⟩
  · simpa using tu_region P Q 2 1 1 3 (by norm_num)
  · simpa using tu_region P Q 1 2 1 3 (by norm_num)
  · simpa using tu_region P Q 1 1 0 2 (by norm_num)
  · intro S hS
    simp only [mem_insert_iff, mem_singleton_iff] at hS
    rcases hS with rfl | rfl | rfl <;> apply region_properties <;> norm_num
  · exact (full_rank P Q (by norm_num) le_rfl).trans hcard
  · exact (full_rank P Q le_rfl (by norm_num)).trans hcard
  · rw [flat_rank, hcard]

end ChanPak
