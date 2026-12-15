module

public import FMS1.Cycbp.ChordBase
import all FMS1.Cycbp.ChordBase

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Cycbp/ChordE.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-
# The chord theorem, part 1: round 1, the near-clique invariant Cl, steps E and F; J(k,2)

Paper: `app_chord.tex`, §"Round 1", §"Step E", §"Step F". Coordinates: `c_x = cv x`; in round `i`
the arc is `I_i = {c_x : -i ≤ x ≤ j+i}` and `y_t = c_{t-i}`.

Status: see the end of the file.
-/

namespace Cycbp

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

open SimpleGraph

variable {k : ℕ}

/-! ## Round 1 -/

/-- **Round 1.** The path `c_{j-1}, …, c_0, c_j, …, c_{k-1}` certifies `c_{j-1} c_{-1}`; by `σ`,
also `c_1 c_{j+1}`. -/
theorem round1 (hk5 : 5 ≤ k) {j : ℕ} (hj2 : 2 ≤ j) (hjk : j + 2 ≤ k) :
    (JJ k j 1).Adj (cv (by omega) ((j : ℤ) - 1)) (cv (by omega) (-1)) ∧
    (JJ k j 1).Adj (cv (by omega) 1) (cv (by omega) ((j : ℤ) + 1)) := by
  have hk2 : 2 ≤ k := by omega
  have h1 : (JJ k j 1).Adj (cv (by omega) ((j : ℤ) - 1)) (cv (by omega) (-1)) := by
    refine JJ_blocks hk2 (i := 0) ⟨(j : ℤ) - 1, false, j⟩ [⟨j, true, k - j⟩] 0 ((j : ℤ) - 1) (-1)
      (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_ (by blk_tac) (by blk_tac)
    jumps
    have := JJ_chord hk2 (j := j) (by omega) (by omega) 0
    convert this using 2
    omega
  exact ⟨h1, JJ_sig' hk2 (by omega) 1 h1 (by ring) (by ring)⟩

/-! ## The near-clique invariant Cl(i) (`j` even) -/

/-- `Cl(i)`: every pair of the arc `I_i = [-i, j+i]`, except the four pairs between `{-i, -i+1}`
and `{j+i-1, j+i}`. (As a predicate on representatives.) -/
def Cl (j i : ℕ) (x y : ℤ) : Prop :=
  -(i : ℤ) ≤ x ∧ x ≤ j + i ∧ -(i : ℤ) ≤ y ∧ y ≤ j + i ∧ x ≠ y ∧
  ¬ ((x = -i ∨ x = -i + 1) ∧ (y = j + i - 1 ∨ y = j + i)) ∧
  ¬ ((y = -i ∨ y = -i + 1) ∧ (x = j + i - 1 ∨ x = j + i))

/-- The pairs of `Cl(i)` are edges of `J_i`. -/
def HoldsCl (k j i : ℕ) (hk : 0 < k) : Prop := ∀ x y, Cl j i x y → (JJ k j i).Adj (cv hk x) (cv hk y)

/-- A jump in round `i` under `Cl(i)`: a pair of `Cl(i)`, a cycle edge, or the chord. -/
theorem adjCl (hk2 : 2 ≤ k) {j i : ℕ} (hj : 0 < j) (hjk : j < k) (H : HoldsCl k j i (by omega))
    {x y : ℤ} (h : Cl j i x y ∨ y = x + 1 ∨ x = y + 1 ∨ y = x + 1 - k ∨ x = y + 1 - k ∨
      (x = 0 ∧ y = j) ∨ (x = j ∧ y = 0)) :
    (JJ k j i).Adj (cv (by omega) x) (cv (by omega) y) := by
  rcases h with h | h | h | h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact H x y h
  · exact JJ_cyc' hk2 j i (Or.inl h)
  · exact JJ_cyc' hk2 j i (Or.inr (Or.inl h))
  · exact JJ_cyc' hk2 j i (Or.inr (Or.inr (Or.inl h)))
  · exact JJ_cyc' hk2 j i (Or.inr (Or.inr (Or.inr h)))
  · exact JJ_chord hk2 hj hjk i
  · exact (JJ_chord hk2 hj hjk i).symm

/-! ## Step E: from Cl(i) with |Y_i| ≥ 2 (`N = j + 2i + 1`, `y_t = c_{t-i}`) -/

section StepE

variable (hk5 : 5 ≤ k) {j i : ℕ} (hj2 : 2 ≤ j) (hje : j % 2 = 0) (hi : 1 ≤ i)
  (hY : j + 2 * i + 3 ≤ k) (H : HoldsCl k j i (by omega))

include hk5 hj2 hje hi hY H

/-- (E1), `L' y_q` for `2 ≤ q ≤ N-4`: `Y⁻, ↓[N-1, q+1], 1, 0, ↑[2, q]`. -/
theorem E1_mid {q : ℕ} (hq2 : 2 ≤ q) (hqN : q + 4 ≤ j + 2 * i + 1) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) ((q : ℤ) - i)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩
    [⟨(j : ℤ) + i, false, j + 2 * i - q⟩, ⟨1 - (i : ℤ), false, 2⟩, ⟨2 - (i : ℤ), true, q - 1⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) ((q : ℤ) - i) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_ (by blk_tac) (by blk_tac)
  jumps <;> exact adjCl hk2 (by omega) (by omega) H (by unfold Cl; omega)

/-- (E1), `L' y_1`: `Y⁻, N-1, N-2, ↑[2, N-3], 0, 1`. -/
theorem E1_one :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) (1 - (i : ℤ))) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩
    [⟨(j : ℤ) + i, false, 2⟩, ⟨2 - (i : ℤ), true, j + 2 * i - 3⟩, ⟨-(i : ℤ), true, 2⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) (1 - (i : ℤ)) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjCl hk2 (by omega) (by omega) H (by unfold Cl; omega)

/-- (E1), `L' y_{N-3}`, `N ≥ 7`: `Y⁻, N-1, N-2, ↑[2, N-4], 0, 1, N-3`. -/
theorem E1_N3 (hN : 7 ≤ j + 2 * i + 1) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) ((j : ℤ) + i - 2)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩
    [⟨(j : ℤ) + i, false, 2⟩, ⟨2 - (i : ℤ), true, j + 2 * i - 4⟩, ⟨-(i : ℤ), true, 2⟩,
      ⟨(j : ℤ) + i - 2, true, 1⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) ((j : ℤ) + i - 2) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjCl hk2 (by omega) (by omega) H (by unfold Cl; omega)

/-- (E1), `L' y_{N-3}`, `N = 5`: `Y⁻, 4, 3, 1, 0, 2` (the jump `y_3 y_1` is the chord). -/
theorem E1_N3_five (hN : j + 2 * i + 1 = 5) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) ((j : ℤ) + i - 2)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩
    [⟨(j : ℤ) + i, false, 2⟩, ⟨1 - (i : ℤ), false, 2⟩, ⟨2 - (i : ℤ), true, 1⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) ((j : ℤ) + i - 2) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjCl hk2 (by omega) (by omega) H (by unfold Cl; omega)

/-- (E1), `L' y_{N-2}`: `Y⁻, N-1, 2, 0, 1, ↑[3, N-2]`. -/
theorem E1_N2 :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) ((j : ℤ) + i - 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩
    [⟨(j : ℤ) + i, true, 1⟩, ⟨2 - (i : ℤ), true, 1⟩, ⟨-(i : ℤ), true, 2⟩,
      ⟨3 - (i : ℤ), true, j + 2 * i - 3⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) ((j : ℤ) + i - 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjCl hk2 (by omega) (by omega) H (by unfold Cl; omega)

/-- **(E1)**, `L' y_q` for `1 ≤ q ≤ N-2`. -/
theorem E1 {q : ℕ} (hq1 : 1 ≤ q) (hqN : q + 2 ≤ j + 2 * i + 1) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) ((q : ℤ) - i)) := by
  rcases (by omega : q = 1 ∨ (2 ≤ q ∧ q + 4 ≤ j + 2 * i + 1) ∨ q + 3 = j + 2 * i + 1 ∨
      q + 2 = j + 2 * i + 1) with h | h | h | h
  · have := E1_one hk5 hj2 hje hi hY H
    rwa [show (1 : ℤ) - i = (q : ℤ) - i by omega] at this
  · exact E1_mid hk5 hj2 hje hi hY H h.1 h.2
  · rcases (by omega : 7 ≤ j + 2 * i + 1 ∨ j + 2 * i + 1 = 5) with h' | h'
    · have := E1_N3 hk5 hj2 hje hi hY H h'
      rwa [show (j : ℤ) + i - 2 = (q : ℤ) - i by omega] at this
    · have := E1_N3_five hk5 hj2 hje hi hY H h'
      rwa [show (j : ℤ) + i - 2 = (q : ℤ) - i by omega] at this
  · have := E1_N2 hk5 hj2 hje hi hY H
    rwa [show (j : ℤ) + i - 1 = (q : ℤ) - i by omega] at this

/-- **(E2)**, `y_1 y_{N-1}`: `1, ↑[3, N-2], 2, 0, Y⁻, N-1`. -/
theorem E2 :
    (JJ k j (i + 1)).Adj (cv (by omega) (1 - (i : ℤ))) (cv (by omega) ((j : ℤ) + i)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨1 - (i : ℤ), true, 1⟩
    [⟨3 - (i : ℤ), true, j + 2 * i - 3⟩, ⟨2 - (i : ℤ), true, 1⟩, ⟨-(i : ℤ), true, 1⟩,
      ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩, ⟨(j : ℤ) + i, true, 1⟩]
    (-(i : ℤ)) (1 - (i : ℤ)) ((j : ℤ) + i) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjCl hk2 (by omega) (by omega) H (by unfold Cl; omega)

/-- **(E3)**, `y_1 y_{N-2}`: `↑[1, N-3], 0, Y⁻, N-1, N-2`. -/
theorem E3 :
    (JJ k j (i + 1)).Adj (cv (by omega) (1 - (i : ℤ))) (cv (by omega) ((j : ℤ) + i - 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨1 - (i : ℤ), true, j + 2 * i - 2⟩
    [⟨-(i : ℤ), true, 1⟩, ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩, ⟨(j : ℤ) + i, false, 2⟩]
    (-(i : ℤ)) (1 - (i : ℤ)) ((j : ℤ) + i - 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjCl hk2 (by omega) (by omega) H (by unfold Cl; omega)

/-- **Step E.** `Cl(i)` and `|Y_i| ≥ 2` give `Cl(i+1)`. -/
theorem stepE : HoldsCl k j (i + 1) (by omega) := by
  have hk2 : 2 ≤ k := by omega
  have hjk : j < k := by omega
  -- pairs with the new vertex c_{-i-1}
  have hL : ∀ y : ℤ, -(i : ℤ) ≤ y → y ≤ (j : ℤ) + i - 1 →
      (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) y) := by
    intro y h0 h1
    rcases (by omega : y = -(i : ℤ) ∨ 1 - (i : ℤ) ≤ y) with h | h
    · exact JJ_cyc' hk2 j (i + 1) (Or.inl (by omega))
    · have := E1 hk5 hj2 hje hi hY H (q := (y + i).toNat) (by omega) (by omega)
      rwa [show ((y + i).toNat : ℤ) - i = y by omega] at this
  -- pairs with the new vertex c_{j+i+1}, by σ
  have hR : ∀ y : ℤ, 1 - (i : ℤ) ≤ y → y ≤ (j : ℤ) + i →
      (JJ k j (i + 1)).Adj (cv (by omega) ((j : ℤ) + i + 1)) (cv (by omega) y) :=
    fun y h0 h1 => JJ_sig' hk2 hjk (i + 1) (hL ((j : ℤ) - y) (by omega) (by omega)) (by ring) (by ring)
  -- pairs inside the old arc
  have hIn : ∀ x y : ℤ, -(i : ℤ) ≤ x → x ≤ (j : ℤ) + i → -(i : ℤ) ≤ y → y ≤ (j : ℤ) + i → x ≠ y →
      ¬ (x = -(i : ℤ) ∧ y = (j : ℤ) + i) → ¬ (y = -(i : ℤ) ∧ x = (j : ℤ) + i) →
      (JJ k j (i + 1)).Adj (cv (by omega) x) (cv (by omega) y) := by
    intro x y hx0 hx1 hy0 hy1 hxy n1 n2
    by_cases hc : Cl j i x y
    · exact JJ_mono (H x y hc)
    unfold Cl at hc
    rcases (by omega : (x = -(i : ℤ) ∧ y = (j : ℤ) + i - 1) ∨ (y = -(i : ℤ) ∧ x = (j : ℤ) + i - 1) ∨
        (x = 1 - (i : ℤ) ∧ y = (j : ℤ) + i) ∨ (y = 1 - (i : ℤ) ∧ x = (j : ℤ) + i) ∨
        (x = 1 - (i : ℤ) ∧ y = (j : ℤ) + i - 1) ∨ (y = 1 - (i : ℤ) ∧ x = (j : ℤ) + i - 1)) with
      h | h | h | h | h | h
    · rw [h.1, h.2]
      exact (JJ_sig' hk2 hjk (i + 1) (E2 hk5 hj2 hje hi hY H) (by ring) (by ring)).symm
    · rw [h.1, h.2]
      exact JJ_sig' hk2 hjk (i + 1) (E2 hk5 hj2 hje hi hY H) (by ring) (by ring)
    · rw [h.1, h.2]; exact E2 hk5 hj2 hje hi hY H
    · rw [h.1, h.2]; exact (E2 hk5 hj2 hje hi hY H).symm
    · rw [h.1, h.2]; exact E3 hk5 hj2 hje hi hY H
    · rw [h.1, h.2]; exact (E3 hk5 hj2 hje hi hY H).symm
  intro x y hC
  unfold Cl at hC
  rcases (by omega : x = -(i : ℤ) - 1 ∨ x = (j : ℤ) + i + 1 ∨ (-(i : ℤ) ≤ x ∧ x ≤ (j : ℤ) + i)) with
    hx | hx | hx <;>
  rcases (by omega : y = -(i : ℤ) - 1 ∨ y = (j : ℤ) + i + 1 ∨ (-(i : ℤ) ≤ y ∧ y ≤ (j : ℤ) + i)) with
    hy | hy | hy
  · omega
  · omega
  · rw [hx]; exact hL y hy.1 (by omega)
  · omega
  · omega
  · rw [hx]; exact hR y (by omega) hy.2
  · rw [hy]; exact (hL x hx.1 (by omega)).symm
  · rw [hy]; exact (hR x (by omega) hx.2).symm
  · exact hIn x y hx.1 hx.2 hy.1 hy.2 (by omega) (by omega) (by omega)

end StepE

/-! ## Step F: from Cl(i₁), where the arc is everything, to K_k -/

/-- **Step F.** If `j + 2i + 1 = k` and `Cl(i)` holds, then `J_{i+1}` is complete. -/
theorem stepF (hk5 : 5 ≤ k) {j i : ℕ} (hj2 : 2 ≤ j) (hjk : j < k) (hN : j + 2 * i + 1 = k)
    (H : HoldsCl k j i (by omega)) : JJ k j (i + 1) = ⊤ := by
  have hk2 : 2 ≤ k := by omega
  have hk : 0 < k := by omega
  have F1 : (JJ k j (i + 1)).Adj (cv hk (-(i : ℤ))) (cv hk ((j : ℤ) + i - 1)) := by
    refine JJ_blocks hk2 (i := i) ⟨-(i : ℤ), true, k - 2⟩ [⟨(j : ℤ) + i, false, 2⟩]
      (-(i : ℤ)) (-(i : ℤ)) ((j : ℤ) + i - 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
      (by blk_tac) (by blk_tac)
    jumps <;> exact adjCl hk2 (by omega) (by omega) H (by unfold Cl; omega)
  have F2 : (JJ k j (i + 1)).Adj (cv hk (1 - (i : ℤ))) (cv hk ((j : ℤ) + i)) := by
    refine JJ_blocks hk2 (i := i) ⟨1 - (i : ℤ), false, 2⟩ [⟨2 - (i : ℤ), true, k - 2⟩]
      (-(i : ℤ)) (1 - (i : ℤ)) ((j : ℤ) + i) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
      (by blk_tac) (by blk_tac)
    jumps <;> exact adjCl hk2 (by omega) (by omega) H (by unfold Cl; omega)
  have F3 : (JJ k j (i + 1)).Adj (cv hk (1 - (i : ℤ))) (cv hk ((j : ℤ) + i - 1)) := by
    refine JJ_blocks hk2 (i := i) ⟨1 - (i : ℤ), false, 2⟩
      [⟨(j : ℤ) + i, true, 1⟩, ⟨2 - (i : ℤ), true, k - 3⟩]
      (-(i : ℤ)) (1 - (i : ℤ)) ((j : ℤ) + i - 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
      (by blk_tac) (by blk_tac)
    jumps <;> exact adjCl hk2 (by omega) (by omega) H (by unfold Cl; omega)
  ext u v
  simp only [top_adj]
  refine ⟨fun h => (JJ k j (i + 1)).ne_of_adj h, fun huv => ?_⟩
  obtain ⟨x, hx0, hx1, rfl⟩ := exists_cv hk u (-(i : ℤ))
  obtain ⟨y, hy0, hy1, rfl⟩ := exists_cv hk v (-(i : ℤ))
  have hxy : x ≠ y := fun e => huv (by rw [e])
  rcases (by unfold Cl; omega : Cl j i x y ∨
      (x = -(i : ℤ) ∧ y = (j : ℤ) + i - 1) ∨ (y = -(i : ℤ) ∧ x = (j : ℤ) + i - 1) ∨
      (x = 1 - (i : ℤ) ∧ y = (j : ℤ) + i) ∨ (y = 1 - (i : ℤ) ∧ x = (j : ℤ) + i) ∨
      (x = 1 - (i : ℤ) ∧ y = (j : ℤ) + i - 1) ∨ (y = 1 - (i : ℤ) ∧ x = (j : ℤ) + i - 1) ∨
      (x = -(i : ℤ) ∧ y = (j : ℤ) + i) ∨ (y = -(i : ℤ) ∧ x = (j : ℤ) + i)) with
    h | h | h | h | h | h | h | h | h
  · exact JJ_mono (H x y h)
  · rw [h.1, h.2]; exact F1
  · rw [h.1, h.2]; exact F1.symm
  · rw [h.1, h.2]; exact F2
  · rw [h.1, h.2]; exact F2.symm
  · rw [h.1, h.2]; exact F3
  · rw [h.1, h.2]; exact F3.symm
  · rw [h.1, h.2]; exact JJ_cyc' hk2 j (i + 1) (Or.inr (Or.inr (Or.inr (by omega))))
  · rw [h.1, h.2]; exact JJ_cyc' hk2 j (i + 1) (Or.inr (Or.inr (Or.inl (by omega))))

/-! ## The chain of Cl's, and J(k,2) -/

/-- From `Cl(i₀)` (`j` even, `k` odd, `i₀ ≥ 1`), `J_{i₁+1}` is complete, `j + 2i₁ + 1 = k`. -/
theorem Cl_finish (hk5 : 5 ≤ k) (hko : k % 2 = 1) {j : ℕ} (hj2 : 2 ≤ j) (hje : j % 2 = 0)
    {i₀ : ℕ} (hi : 1 ≤ i₀) (hroom : j + 2 * i₀ + 1 ≤ k) (H : HoldsCl k j i₀ (by omega)) :
    JJ k j ((k - 1 - j) / 2 + 1) = ⊤ := by
  have chain : ∀ t, i₀ + t ≤ (k - 1 - j) / 2 → HoldsCl k j (i₀ + t) (by omega) := by
    intro t
    induction t with
    | zero => intro _; exact H
    | succ t ih =>
      intro ht
      exact stepE hk5 hj2 hje (i := i₀ + t) (by omega) (by omega) (ih (by omega))
  have h := chain ((k - 1 - j) / 2 - i₀) (by omega)
  rw [show i₀ + ((k - 1 - j) / 2 - i₀) = (k - 1 - j) / 2 by omega] at h
  exact stepF hk5 hj2 (by omega) (by omega) h

/-- `Cl(1)` for `j = 2`, from round 1. -/
theorem Cl_one_two (hk5 : 5 ≤ k) : HoldsCl k 2 1 (by omega) := by
  have hk2 : 2 ≤ k := by omega
  obtain ⟨r1, r2⟩ := round1 hk5 (j := 2) le_rfl (by omega)
  intro x y hC
  unfold Cl at hC
  rcases (by omega : y = x + 1 ∨ x = y + 1 ∨ (x = 1 ∧ y = -1) ∨ (x = -1 ∧ y = 1) ∨
      (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1)) with h | h | h | h | h | h
  · exact JJ_cyc' hk2 2 1 (Or.inl h)
  · exact JJ_cyc' hk2 2 1 (Or.inr (Or.inl h))
  · rw [h.1, h.2]; convert r1 using 3 <;> norm_num
  · rw [h.1, h.2]; convert r1.symm using 3 <;> norm_num
  · rw [h.1, h.2]; convert r2 using 3 <;> norm_num
  · rw [h.1, h.2]; convert r2.symm using 3 <;> norm_num

/-- **Chord theorem, `j = 2`:** `J(k,2)` is complete after `h = (k-1)/2` rounds (odd `k ≥ 5`). -/
theorem chord_two (hk5 : 5 ≤ k) (hko : k % 2 = 1) : JJ k 2 ((k - 1) / 2) = ⊤ := by
  have := Cl_finish hk5 hko (j := 2) le_rfl rfl le_rfl (by omega) (Cl_one_two hk5)
  rwa [show (k - 1 - 2) / 2 + 1 = (k - 1) / 2 by omega] at this

end Cycbp
