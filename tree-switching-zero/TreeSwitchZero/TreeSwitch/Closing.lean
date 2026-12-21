/- Adapted from tree-switching. Local import paths moved under TreeSwitchZero. -/
module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace TreeSwitch
open Finset

theorem support_le {s d l t : ℕ}
    (hcube : s ≤ 2 * (d + l)) (hl : l ≤ t) (hsmall : s ≤ 4*t → l = 0) :
    s ≤ 4*d := by omega

/-- The ordered version of the last weighted contradiction.
    N i indexes the distinct other high neighbours of i. -/
theorem no_high_obstruction {ι : Type*} (I : Finset ι) (N : ι → Finset ι)
    (W : ι → ℝ) (S : ι → ℕ) (hI : I.Nonempty)
    (hN : ∀ i ∈ I, N i ⊆ I) (hw : ∀ i ∈ I, 32 ≤ W i)
    (hs : ∀ i ∈ I, S i ≤ 4*(N i).card)
    (htree : (∑ i ∈ I, (W i ^ 2 + W i * ∑ j ∈ N i, W j)) ≤
      8 * ∑ i ∈ I, W i * S i) : False := by
  rw [mul_sum] at htree
  refine (not_lt_of_ge htree) (sum_lt_sum_of_nonempty hI fun i hi => ?_)
  have hsum := sum_le_sum (s := N i) (f := fun _ => (32 : ℝ)) (g := W)
    fun j hj => hw j (hN i hi hj)
  rw [sum_const, nsmul_eq_mul] at hsum
  have hcard : (S i : ℝ) ≤ 4 * ((N i).card : ℝ) := by exact_mod_cast hs i hi
  have hi' : 0 < W i := by linarith [hw i hi]
  have hm := mul_le_mul_of_nonneg_left
    (show 8 * (S i : ℝ) ≤ ∑ j ∈ N i, W j by linarith) hi'.le
  linarith [sq_pos_of_pos hi']

/-- Bound total multiplicity from a fixed exceptional set and a cap per value. -/
theorem count_misses (m : Multiset ℝ) (F : Finset ℝ) (R : ℕ)
    (hF : ∀ x ∈ m, x ∈ F) (hR : ∀ x ∈ m, m.count x < R) :
    m.card ≤ F.card * (R - 1) := by
  have hs : m.toFinset ⊆ F := fun x hx => hF x (Multiset.mem_toFinset.mp hx)
  calc
    m.card = ∑ x ∈ m.toFinset, m.count x := m.toFinset_sum_count_eq.symm
    _ ≤ ∑ _x ∈ m.toFinset, (R - 1) := sum_le_sum fun x hx => by
      have := hR x (Multiset.mem_toFinset.mp hx)
      omega
    _ ≤ F.card * (R - 1) := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_card hs)

end TreeSwitch
