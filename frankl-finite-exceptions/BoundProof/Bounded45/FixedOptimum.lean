module

public import Chord.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The positive fixed-deficit benchmark is attained strictly inside the
capacity range in §6. -/

namespace Bounded45

open Finset
open scoped BigOperators

/-- A feasible index in the fixed-deficit benchmark is strictly below the deficit. -/
theorem fixedCandidate_lt {d K : ℕ} {c L : ℝ} (hc : 1 ≤ c) (hL : 0 < L)
    (hK : c * (K + L) ≤ d) : K < d := by
  have hle : (K : ℝ) + L ≤ c * (K + L) := by
    simpa using mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (K : ℝ) + L)
  exact_mod_cast (show (K : ℝ) < d by linarith)

theorem fixedCandidate_at_capacity {d K : ℕ} {c L : ℝ} (hK : K < d)
    (hcap : c * (K + L) = d) : Chord.candidate d c L K = 0 := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [Chord.candidate, hcap, div_self hd, Chord.binCDF]
  apply sum_eq_zero
  intro j hj
  have hj' : j ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hj)
  simp [show d - j ≠ 0 by omega]

theorem fixedBenchmark_attained {d : ℕ} {c L : ℝ} (hc : 1 ≤ c) (hL : 0 < L)
    (hcap : c * L < d) :
    0 < Chord.V d c L ∧ ∃ K : ℕ, K < d ∧ c * (K + L) < d ∧
      Chord.candidate d c L K = Chord.V d c L := by
  classical
  let I := (range d).filter fun K : ℕ => c * (K + L) ≤ d
  let S := insert 0 (I.image (Chord.candidate d c L))
  have hI : (↑I : Set ℕ) = {K : ℕ | c * (K + L) ≤ d} := by
    ext K
    simp only [I, mem_coe, mem_filter, mem_range, Set.mem_ofPred_eq]
    exact ⟨And.right, fun h => ⟨fixedCandidate_lt hc hL h, h⟩⟩
  have hS : (↑S : Set ℝ) = insert 0 (Chord.candidate d c L '' {K : ℕ | c * (K + L) ≤ d}) := by
    simp only [S, coe_insert, coe_image, hI]
  have hn : S.Nonempty := insert_nonempty _ _
  have hmax : Chord.V d c L = S.max' hn := by
    rw [Chord.V, ← hS, hn.csSup_eq_max']
  have h0 : Chord.candidate d c L 0 ∈ S := by
    have h0' : c * ((0 : ℕ) + L) ≤ d := by simpa using hcap.le
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr
      ⟨mem_range.mpr (fixedCandidate_lt hc hL h0'), h0'⟩))
  have hdpos : 0 < (d : ℝ) := lt_of_le_of_lt (mul_nonneg (by linarith) hL.le) hcap
  have h0pos : 0 < Chord.candidate d c L 0 := by
    simp only [Chord.candidate, Chord.binCDF, range_one, sum_singleton,
      Nat.cast_zero, zero_add, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
      Nat.sub_zero]
    exact pow_pos (sub_pos.mpr ((div_lt_one hdpos).mpr hcap)) _
  have hV := h0pos.trans_le (S.le_max' _ h0)
  obtain he | he := mem_insert.mp (max'_mem S hn)
  · linarith
  · obtain ⟨K, hKi, hKeq⟩ := mem_image.mp he
    obtain ⟨hKd, hKcap⟩ := mem_filter.mp hKi
    have hKd' := mem_range.mp hKd
    have hKstrict : c * (K + L) < d := by
      by_contra! hnK
      have hzero := fixedCandidate_at_capacity hKd' (hKcap.antisymm hnK)
      linarith
    exact ⟨hmax.symm ▸ hV, K, hKd', hKstrict, hKeq.trans hmax.symm⟩

end Bounded45
