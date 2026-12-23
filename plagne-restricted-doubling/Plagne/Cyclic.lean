module

public import Plagne.Transfer
public import Bajnok
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section


/-! # The cyclic odd base case, from the cyclic case of Wang (`Bajnok.wang_proposition_2_1`) -/

open Finset
open scoped Pointwise

namespace Plagne

lemma wedge_eq_rs {n : ℕ} (A : Finset (ZMod n)) : Bajnok.wedge A A = rs A := by
  ext z; rw [Bajnok.mem_wedge, mem_rs]

lemma zmod_two_mul_eq_zero {n : ℕ} (hn : Odd n) {y : ZMod n} (h : y + y = 0) : y = 0 := by
  obtain ⟨r, rfl⟩ := hn
  have h1 : ((r + 1 : ℕ) : ZMod (2 * r + 1)) * 2 = 1 := by
    have : ((2 * r + 1 : ℕ) : ZMod (2 * r + 1)) = 0 := ZMod.natCast_self _
    push_cast at this ⊢
    linear_combination this
  calc y = ((r + 1 : ℕ) : ZMod (2 * r + 1)) * 2 * y := by rw [h1, one_mul]
    _ = ((r + 1 : ℕ) : ZMod (2 * r + 1)) * (y + y) := by ring
    _ = 0 := by rw [h, mul_zero]

theorem P_zmod_odd {n : ℕ} [NeZero n] (hn : Odd n) : P (ZMod n) := by
  classical
  intro A hA
  rw [Nat.card_zmod]
  have hm := card_pos.mpr hA
  have hu := u_le_two_mul n hm
  by_cases hD : A + A ⊆ rs A
  · have := u_le_card_add (G := ZMod n) hA
    rw [Nat.card_zmod] at this
    have := card_le_card hD
    omega
  obtain ⟨z, hz, hzr⟩ := not_subset.mp hD
  have w := Bajnok.wang_proposition_2_1 A A z hz
  rw [wedge_eq_rs] at w
  have rep : Bajnok.representations A A z ≤ 1 := by
    unfold Bajnok.representations
    rw [card_le_one]
    intro x hx y hy
    simp only [mem_filter] at hx hy
    have dx : x + x = z := by
      by_contra ne
      exact hzr (mem_rs.mpr ⟨x, hx.1, z - x, hx.2,
        fun e => ne (by nth_rewrite 2 [e]; abel), by abel⟩)
    have dy : y + y = z := by
      by_contra ne
      exact hzr (mem_rs.mpr ⟨y, hy.1, z - y, hy.2,
        fun e => ne (by nth_rewrite 2 [e]; abel), by abel⟩)
    have : x - y = 0 := zmod_two_mul_eq_zero hn (by
      calc x - y + (x - y) = (x + x) - (y + y) := by abel
        _ = 0 := by rw [dx, dy, sub_self])
    exact sub_eq_zero.mp this
  omega

theorem P_cyclic_odd (G : Type*) [AddCommGroup G] [Finite G] [IsAddCyclic G]
    (hodd : Odd (Nat.card G)) : P G := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  exact P_of_equiv (zmodAddCyclicAddEquiv inferInstance).symm (P_zmod_odd hodd)

end Plagne
