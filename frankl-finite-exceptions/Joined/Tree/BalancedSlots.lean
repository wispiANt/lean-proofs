module

public import Mathlib.Tactic
public import Joined.Tree.Slots

@[expose] public section

open Finset

namespace WindowTree

/-- Marked repeats occupy the first slots of the common cyclic assignment.
Ordinary repeats continue the cycle at the next slot. -/
def receivedSlots (first count rows : ℕ) (recipients : Finset ℕ) : Finset ℕ :=
  (Finset.Ico first (first + count)).filter (fun j => j % rows ∈ recipients)

theorem receivedSlots_split (marks ordinary rows : ℕ) (I : Finset ℕ) :
    receivedSlots 0 (marks+ordinary) rows I =
      receivedSlots 0 marks rows I ∪ receivedSlots marks ordinary rows I := by
  ext j
  by_cases h : j % rows ∈ I <;> simp [receivedSlots, h]; omega

theorem receivedMarkedSlots_card (marks rows : ℕ) (I : Finset ℕ) :
    (receivedSlots 0 marks rows I).card ≤ I.card * (marks / rows + 1) := by
  let S := receivedSlots 0 marks rows I
  have hmap (j : ℕ) (hj : j ∈ S) : j % rows ∈ I := (mem_filter.mp hj).2
  rw [card_eq_sum_card_fiberwise (f := fun j => j % rows) (t := I) hmap]
  calc
    _ ≤ ∑ _i ∈ I, (marks / rows + 1) := by
      refine sum_le_sum fun i _ => ?_
      refine (card_le_card (s := S.filter (fun j => j % rows = i))
        (t := (range marks).filter fun j => j % rows = i) ?_).trans
        (cyclic_marked_slots marks rows i)
      intro j hj
      obtain ⟨hj', hres⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr (by simpa using (mem_Ico.mp (mem_filter.mp hj').1).2), hres⟩
    _ = _ := by simp

/-- The marked-slot density is bounded by a constant over the actual
part size. This uses at most r marks and the row balance in each half. -/
theorem marked_slot_density_bound {r rows marks pool population : ℕ}
    (I : Finset ℕ) (g : ℝ) (hg : 0 < g) (hr : 0 < r) (hI : I.Nonempty)
    (hrows : r ≤ 3*rows) (hmarks : marks ≤ r)
    (hpool : (I.card : ℝ)*g/2 ≤ pool) (hpop : (r : ℝ)*g/2 ≤ population) :
    max ((marks : ℝ) / population)
      (((receivedSlots 0 marks rows I).card : ℝ) / pool) ≤ 8 / g := by
  have hrows' : 0 < rows := by omega
  have hquot : marks / rows ≤ 3 := (Nat.div_le_iff_le_mul hrows').mpr (by omega)
  have hi : (receivedSlots 0 marks rows I).card ≤ I.card*4 :=
    (receivedMarkedSlots_card marks rows I).trans (Nat.mul_le_mul_left _ (by omega))
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hI' : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  have hp : (0 : ℝ) < pool := (by positivity : 0 < (I.card : ℝ)*g/2).trans_le hpool
  have hm : (0 : ℝ) < population := (by positivity : 0 < (r : ℝ)*g/2).trans_le hpop
  apply max_le
  · have ha : (marks : ℝ) ≤ r := by exact_mod_cast hmarks
    rw [div_le_div_iff₀ hm hg]
    nlinarith only [mul_le_mul_of_nonneg_right ha hg.le, hpop, (show (0 : ℝ) ≤ population from Nat.cast_nonneg _)]
  · have ha : ((receivedSlots 0 marks rows I).card : ℝ) ≤ I.card*4 := by exact_mod_cast hi
    rw [div_le_div_iff₀ hp hg]
    nlinarith only [mul_le_mul_of_nonneg_right ha hg.le, hpool]

end WindowTree
