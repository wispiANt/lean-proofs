module

public import FMS1.Cycbp.ChordE
import all FMS1.Cycbp.ChordE

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Cycbp/ChordA.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-
# The chord theorem, part 2: `j` odd — the invariant Arc, step A, Last, step L; J(k,3)

Paper: `app_chord.tex`, §"Step A", §"Step L". In round `i` the arc is `I_i = [-i, j+i]`,
`y_t = c_{t-i}` (`0 ≤ t ≤ 2N-1`, `2N = j + 2i + 1`), the run `Y = Y_i = c_{j+i+1} … c_{k-i-1}` goes
from `R' = c_{j+i+1}` to `L' = c_{-i-1}`. For odd `j` a pair is bichromatic iff its index difference
is odd.

Status: see the end of the file.
-/

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

/-- `Arc(i)` (paper: BA(i)), `j` odd, `i ≥ i₀ = (j-1)/2`: the bichromatic pairs of `I_i = [-i, j+i]`,
except `c_{-i} c_{j+i}`, `c_{-i+1} c_{j+i-1}` and, for `i = i₀` only, `c_{i₀-1} c_{j-i₀+1}`. -/
def Arc (j i : ℕ) (x y : ℤ) : Prop :=
  -(i : ℤ) ≤ x ∧ x ≤ j + i ∧ -(i : ℤ) ≤ y ∧ y ≤ j + i ∧ (x + y) % 2 = 1 ∧
  ¬ (x = -i ∧ y = j + i) ∧ ¬ (y = -i ∧ x = j + i) ∧
  ¬ (x = -i + 1 ∧ y = j + i - 1) ∧ ¬ (y = -i + 1 ∧ x = j + i - 1) ∧
  ¬ (2 * i + 1 = j ∧ x = (i : ℤ) - 1 ∧ y = (j : ℤ) - i + 1) ∧
  ¬ (2 * i + 1 = j ∧ y = (i : ℤ) - 1 ∧ x = (j : ℤ) - i + 1)

def HoldsArc (k j i : ℕ) (hk : 0 < k) : Prop :=
  ∀ x y, Arc j i x y → (JJ k j i).Adj (cv hk x) (cv hk y)

theorem adjArc (hk2 : 2 ≤ k) {j i : ℕ} (hj : 0 < j) (hjk : j < k) (H : HoldsArc k j i (by omega))
    {x y : ℤ} (h : Arc j i x y ∨ y = x + 1 ∨ x = y + 1 ∨ y = x + 1 - k ∨ x = y + 1 - k ∨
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

/-! ## Step A -/

section StepA

variable (hk5 : 5 ≤ k) {j i : ℕ} (hj3 : 3 ≤ j) (hjo : j % 2 = 1) (hi : j ≤ 2 * i + 1)
  (hY : j + 2 * i + 2 ≤ k) (H : HoldsArc k j i (by omega))

include hk5 hj3 hjo hi hY H

/-- (A1), `L' y_q`, `q` even, `2 ≤ q ≤ 2N-4`: `Y⁻, ↓[2N-1, q+1], ↑[0, q]`. -/
theorem A1_mid {q : ℕ} (hq2 : 2 ≤ q) (hqe : q % 2 = 0) (hqN : q + 4 ≤ j + 2 * i + 1) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) ((q : ℤ) - i)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩
    [⟨(j : ℤ) + i, false, j + 2 * i - q⟩, ⟨-(i : ℤ), true, q + 1⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) ((q : ℤ) - i) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjArc hk2 (by omega) (by omega) H (by unfold Arc; omega)

/-- (A1), `L' y_{2N-2}`: `Y⁻, 2N-1, ↓[2N-4, 0], 2N-3, 2N-2`. -/
theorem A1_top :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) ((j : ℤ) + i - 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩
    [⟨(j : ℤ) + i, true, 1⟩, ⟨(j : ℤ) + i - 3, false, j + 2 * i - 2⟩, ⟨(j : ℤ) + i - 2, true, 2⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) ((j : ℤ) + i - 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjArc hk2 (by omega) (by omega) H (by unfold Arc; omega)

/-- **(A1)**: `L' y` for every `y ∈ I_i` with `y + i` even. -/
theorem A1 {y : ℤ} (h0 : -(i : ℤ) ≤ y) (h1 : y ≤ (j : ℤ) + i) (he : (y + i) % 2 = 0) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  rcases (by omega : y = -(i : ℤ) ∨ y = (j : ℤ) + i - 1 ∨ (2 - (i : ℤ) ≤ y ∧ y ≤ (j : ℤ) + i - 3)) with
    h | h | h
  · exact JJ_cyc' hk2 j (i + 1) (Or.inl (by omega))
  · rw [h]; exact A1_top hk5 hj3 hjo hi hY H
  · have := A1_mid hk5 hj3 hjo hi hY H (q := (y + i).toNat) (by omega) (by omega) (by omega)
    rwa [show ((y + i).toNat : ℤ) - i = y by omega] at this

/-- **(A1) by σ**: `R' y` for every `y ∈ I_i` with `y + i` odd. -/
theorem A1' {y : ℤ} (h0 : -(i : ℤ) ≤ y) (h1 : y ≤ (j : ℤ) + i) (ho : (y + i) % 2 = 1) :
    (JJ k j (i + 1)).Adj (cv (by omega) ((j : ℤ) + i + 1)) (cv (by omega) y) :=
  JJ_sig' (by omega) (by omega) (i + 1)
    (A1 hk5 hj3 hjo hi hY H (y := (j : ℤ) - y) (by omega) (by omega) (by omega)) (by ring) (by ring)

/-- **(A2)**, `y_1 y_{2N-2}`: `1, 0, Y⁻, 2N-1, ↑[2, 2N-2]`. -/
theorem A2 :
    (JJ k j (i + 1)).Adj (cv (by omega) (1 - (i : ℤ))) (cv (by omega) ((j : ℤ) + i - 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨1 - (i : ℤ), false, 2⟩
    [⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩, ⟨(j : ℤ) + i, true, 1⟩,
      ⟨2 - (i : ℤ), true, j + 2 * i - 2⟩]
    (-(i : ℤ)) (1 - (i : ℤ)) ((j : ℤ) + i - 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjArc hk2 (by omega) (by omega) H (by unfold Arc; omega)

omit hj3 hi in
/-- **(A3)**, `i = i₀`, `j ≥ 5`: `y_{N-2} y_{N+1}`: `↓[N-2, 0], Y⁻, ↓[2N-1, N+2], N-1, N, N+1`. -/
theorem A3 (hi0 : 2 * i + 1 = j) (hj5 : 5 ≤ j) :
    (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) - 1)) (cv (by omega) ((j : ℤ) - i + 1)) := by
  have hk2 : 2 ≤ k := by omega
  -- here N = j, y_t = c_{t-i}: y_{N-2} = c_{i-1}, y_{N+1} = c_{j-i+1}
  refine JJ_blocks hk2 (i := i) ⟨(i : ℤ) - 1, false, j - 1⟩
    [⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩, ⟨(j : ℤ) + i, false, j - 2⟩,
      ⟨(i : ℤ), true, 3⟩]
    (-(i : ℤ)) ((i : ℤ) - 1) ((j : ℤ) - i + 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjArc hk2 (by omega) (by omega) H (by unfold Arc; omega)

/-- The pairs inside `I_i` that `Arc(i)` excepts, other than `c_{-i} c_{j+i}`, are edges of `J_{i+1}`. -/
theorem A_inner {x y : ℤ} (hx0 : -(i : ℤ) ≤ x) (hx1 : x ≤ (j : ℤ) + i) (hy0 : -(i : ℤ) ≤ y)
    (hy1 : y ≤ (j : ℤ) + i) (hp : (x + y) % 2 = 1) (n1 : ¬ (x = -(i : ℤ) ∧ y = (j : ℤ) + i))
    (n2 : ¬ (y = -(i : ℤ) ∧ x = (j : ℤ) + i)) :
    (JJ k j (i + 1)).Adj (cv (by omega) x) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  by_cases hc : Arc j i x y
  · exact JJ_mono (H x y hc)
  unfold Arc at hc
  rcases (by omega : (x = 1 - (i : ℤ) ∧ y = (j : ℤ) + i - 1) ∨ (y = 1 - (i : ℤ) ∧ x = (j : ℤ) + i - 1) ∨
      (2 * i + 1 = j ∧ x = (i : ℤ) - 1 ∧ y = (j : ℤ) - i + 1) ∨
      (2 * i + 1 = j ∧ y = (i : ℤ) - 1 ∧ x = (j : ℤ) - i + 1)) with h | h | h | h
  · rw [h.1, h.2]; exact A2 hk5 hj3 hjo hi hY H
  · rw [h.1, h.2]; exact (A2 hk5 hj3 hjo hi hY H).symm
  · rcases (by omega : 5 ≤ j ∨ j = 3) with hj | hj
    · rw [h.2.1, h.2.2]; exact A3 hk5 hjo hY H h.1 hj
    · -- j = 3, i = 1: the pair is the chord c_0 c_3
      rw [h.2.1, h.2.2]
      exact JJ_mono (adjArc hk2 (by omega) (by omega) H (by omega))
  · rcases (by omega : 5 ≤ j ∨ j = 3) with hj | hj
    · rw [h.2.1, h.2.2]; exact (A3 hk5 hjo hY H h.1 hj).symm
    · rw [h.2.1, h.2.2]
      exact JJ_mono (adjArc hk2 (by omega) (by omega) H (by omega))

/-- **Step A, `|Y_i| ≥ 3`:** `Arc(i+1)`. -/
theorem stepA : HoldsArc k j (i + 1) (by omega) := by
  intro x y hC
  unfold Arc at hC
  rcases (by omega : x = -(i : ℤ) - 1 ∨ x = (j : ℤ) + i + 1 ∨ (-(i : ℤ) ≤ x ∧ x ≤ (j : ℤ) + i)) with
    hx | hx | hx <;>
  rcases (by omega : y = -(i : ℤ) - 1 ∨ y = (j : ℤ) + i + 1 ∨ (-(i : ℤ) ≤ y ∧ y ≤ (j : ℤ) + i)) with
    hy | hy | hy
  · omega
  · omega
  · rw [hx]; exact A1 hk5 hj3 hjo hi hY H hy.1 hy.2 (by omega)
  · omega
  · omega
  · rw [hx]; exact A1' hk5 hj3 hjo hi hY H hy.1 hy.2 (by omega)
  · rw [hy]; exact (A1 hk5 hj3 hjo hi hY H hx.1 hx.2 (by omega)).symm
  · rw [hy]; exact (A1' hk5 hj3 hjo hi hY H hx.1 hx.2 (by omega)).symm
  · exact A_inner hk5 hj3 hjo hi hY H hx.1 hx.2 hy.1 hy.2 (by omega) (by omega) (by omega)

end StepA

/-! ## Last and step L -/

/-- `Last` (`j` odd, `j + 2i + 2 = k`, `u = c_{j+i+1}` the only vertex outside `I_i`): every
bichromatic pair of `I_i` except `c_{-i} c_{j+i}`, and every pair `u v`. -/
def LastP (j i : ℕ) (x y : ℤ) : Prop :=
  (-(i : ℤ) ≤ x ∧ x ≤ j + i ∧ -(i : ℤ) ≤ y ∧ y ≤ j + i ∧ (x + y) % 2 = 1 ∧
    ¬ (x = -i ∧ y = j + i) ∧ ¬ (y = -i ∧ x = j + i)) ∨
  (x = j + i + 1 ∧ -(i : ℤ) ≤ y ∧ y ≤ j + i) ∨ (y = j + i + 1 ∧ -(i : ℤ) ≤ x ∧ x ≤ j + i)

/-- `Last` with arc index `i`, as edges of `J_r` (it is used with `r = i + 1`). -/
def HoldsLast (k j i r : ℕ) (hk : 0 < k) : Prop :=
  ∀ x y, LastP j i x y → (JJ k j r).Adj (cv hk x) (cv hk y)

/-- **Step A, `|Y_i| = 1`:** `Last` after round `i + 1`. -/
theorem stepA_last (hk5 : 5 ≤ k) {j i : ℕ} (hj3 : 3 ≤ j) (hjo : j % 2 = 1) (hi : j ≤ 2 * i + 1)
    (hY : j + 2 * i + 2 = k) (H : HoldsArc k j i (by omega)) : HoldsLast k j i (i + 1) (by omega) := by
  have hk : 0 < k := by omega
  have hu : cv hk (-(i : ℤ) - 1) = cv hk ((j : ℤ) + i + 1) := (cv_congr hk (by omega)).symm
  intro x y hC
  unfold LastP at hC
  rcases hC with hC | ⟨hx, hy0, hy1⟩ | ⟨hy, hx0, hx1⟩
  · exact A_inner hk5 hj3 hjo hi hY.le H hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1 hC.2.2.2.2.1
      hC.2.2.2.2.2.1 hC.2.2.2.2.2.2
  · rw [hx]
    rcases Int.emod_two_eq_zero_or_one (y + i) with h | h
    · have := A1 hk5 hj3 hjo hi hY.le H hy0 hy1 h
      rwa [hu] at this
    · exact A1' hk5 hj3 hjo hi hY.le H hy0 hy1 h
  · rw [hy]
    rcases Int.emod_two_eq_zero_or_one (x + i) with h | h
    · have := (A1 hk5 hj3 hjo hi hY.le H hx0 hx1 h).symm
      rwa [hu] at this
    · exact (A1' hk5 hj3 hjo hi hY.le H hx0 hx1 h).symm

theorem adjLast (hk2 : 2 ≤ k) {j i r : ℕ} (H : HoldsLast k j i r (by omega))
    {x y : ℤ} (h : LastP j i x y ∨ y = x + 1 ∨ x = y + 1) :
    (JJ k j r).Adj (cv (by omega) x) (cv (by omega) y) := by
  rcases h with h | h | h
  · exact H x y h
  · exact JJ_cyc' hk2 j r (Or.inl h)
  · exact JJ_cyc' hk2 j r (Or.inr (Or.inl h))

/-- **Step L.** From `Last` (`j + 2i + 2 = k`) in `J_r`, `J_{r+1}` is complete. Here `y_t = c_{t-i}`,
`2N - 1 = j + 2i`, `u = c_{j+i+1}`. -/
theorem stepL (hk5 : 5 ≤ k) {j i r : ℕ} (hjo : j % 2 = 1) (hY : j + 2 * i + 2 = k)
    (H : HoldsLast k j i r (by omega)) : JJ k j (r + 1) = ⊤ := by
  have hk2 : 2 ≤ k := by omega
  have hk : 0 < k := by omega
  -- y_0 y_{2N-1}: 0, u, ↑[1, 2N-1]
  have L0 : (JJ k j (r + 1)).Adj (cv hk (-(i : ℤ))) (cv hk ((j : ℤ) + i)) := by
    refine JJ_blocks hk2 (i := r) ⟨-(i : ℤ), true, 1⟩
      [⟨(j : ℤ) + i + 1, true, 1⟩, ⟨1 - (i : ℤ), true, j + 2 * i⟩]
      (-(i : ℤ)) (-(i : ℤ)) ((j : ℤ) + i) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
      (by blk_tac) (by blk_tac)
    jumps <;> exact adjLast hk2 H (by unfold LastP; omega)
  -- p < q both even (t-indices): ↓[p, 0], ↑[p+1, q-1], u, ↓[2N-1, q]
  have Le : ∀ p q : ℕ, p % 2 = 0 → q % 2 = 0 → p < q → q ≤ j + 2 * i →
      (JJ k j (r + 1)).Adj (cv hk ((p : ℤ) - i)) (cv hk ((q : ℤ) - i)) := by
    intro p q hp hq hpq hqN
    refine JJ_blocks hk2 (i := r) ⟨(p : ℤ) - i, false, p + 1⟩
      [⟨(p : ℤ) + 1 - i, true, q - p - 1⟩, ⟨(j : ℤ) + i + 1, true, 1⟩,
        ⟨(j : ℤ) + i, false, j + 2 * i + 1 - q⟩]
      (-(i : ℤ)) ((p : ℤ) - i) ((q : ℤ) - i) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
      (by blk_tac) (by blk_tac)
    jumps <;> exact adjLast hk2 H (by unfold LastP; omega)
  -- p < q both odd: ↑[q, 2N-1], ↓[q-1, p+1], u, ↑[0, p]
  have Lo : ∀ p q : ℕ, p % 2 = 1 → q % 2 = 1 → p < q → q ≤ j + 2 * i →
      (JJ k j (r + 1)).Adj (cv hk ((q : ℤ) - i)) (cv hk ((p : ℤ) - i)) := by
    intro p q hp hq hpq hqN
    refine JJ_blocks hk2 (i := r) ⟨(q : ℤ) - i, true, j + 2 * i + 1 - q⟩
      [⟨(q : ℤ) - 1 - i, false, q - p - 1⟩, ⟨(j : ℤ) + i + 1, true, 1⟩, ⟨-(i : ℤ), true, p + 1⟩]
      (-(i : ℤ)) ((q : ℤ) - i) ((p : ℤ) - i) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
      (by blk_tac) (by blk_tac)
    jumps <;> exact adjLast hk2 H (by unfold LastP; omega)
  ext u v
  simp only [top_adj]
  refine ⟨fun h => (JJ k j (r + 1)).ne_of_adj h, fun huv => ?_⟩
  obtain ⟨x, hx0, hx1, rfl⟩ := exists_cv hk u (-(i : ℤ))
  obtain ⟨y, hy0, hy1, rfl⟩ := exists_cv hk v (-(i : ℤ))
  have hxy : x ≠ y := fun e => huv (by rw [e])
  by_cases hl : LastP j i x y
  · exact JJ_mono (H x y hl)
  unfold LastP at hl
  by_cases hp : (x + y) % 2 = 1
  · rcases (by omega : (x = -(i : ℤ) ∧ y = (j : ℤ) + i) ∨ (y = -(i : ℤ) ∧ x = (j : ℤ) + i)) with h | h
    · rw [h.1, h.2]; exact L0
    · rw [h.1, h.2]; exact L0.symm
  have ex : ((x + i).toNat : ℤ) - i = x := by omega
  have ey : ((y + i).toNat : ℤ) - i = y := by omega
  rcases Int.emod_two_eq_zero_or_one (x + i) with hxe | hxo <;>
  rcases (by omega : x < y ∨ y < x) with hlt | hlt
  · have := Le (x + i).toNat (y + i).toNat (by omega) (by omega) (by omega) (by omega)
    rwa [ex, ey] at this
  · have := Le (y + i).toNat (x + i).toNat (by omega) (by omega) (by omega) (by omega)
    rw [ex, ey] at this
    exact this.symm
  · have := Lo (x + i).toNat (y + i).toNat (by omega) (by omega) (by omega) (by omega)
    rw [ex, ey] at this
    exact this.symm
  · have := Lo (y + i).toNat (x + i).toNat (by omega) (by omega) (by omega) (by omega)
    rwa [ex, ey] at this

/-! ## The odd chain and J(k,3) -/

/-- From `Arc(i₀)` (`j` odd, `k` odd, `2 i₀ + 1 ≥ j`, `j + 2 i₀ + 2 ≤ k`), `J_{i₁+2}` is complete,
`i₁ = (k - 2 - j)/2`. -/
theorem Arc_finish (hk5 : 5 ≤ k) (hko : k % 2 = 1) {j : ℕ} (hj3 : 3 ≤ j) (hjo : j % 2 = 1)
    {i₀ : ℕ} (hi : j ≤ 2 * i₀ + 1) (hroom : j + 2 * i₀ + 2 ≤ k) (H : HoldsArc k j i₀ (by omega)) :
    JJ k j ((k - 2 - j) / 2 + 2) = ⊤ := by
  have chain : ∀ t, i₀ + t ≤ (k - 2 - j) / 2 → HoldsArc k j (i₀ + t) (by omega) := by
    intro t
    induction t with
    | zero => intro _; exact H
    | succ t ih =>
      intro ht
      exact stepA hk5 hj3 hjo (i := i₀ + t) (by omega) (by omega) (ih (by omega))
  have h := chain ((k - 2 - j) / 2 - i₀) (by omega)
  rw [show i₀ + ((k - 2 - j) / 2 - i₀) = (k - 2 - j) / 2 by omega] at h
  have hl := stepA_last hk5 hj3 hjo (by omega) (by omega) h
  exact stepL hk5 hjo (by omega) hl

/-- `Arc(1)` for `j = 3`, from round 1. -/
theorem Arc_one_three (hk5 : 5 ≤ k) : HoldsArc k 3 1 (by omega) := by
  have hk2 : 2 ≤ k := by omega
  obtain ⟨r1, r2⟩ := round1 hk5 (j := 3) (by omega) (by omega)
  intro x y hC
  unfold Arc at hC
  rcases (by omega : y = x + 1 ∨ x = y + 1 ∨ (x = 2 ∧ y = -1) ∨ (x = -1 ∧ y = 2) ∨
      (x = 1 ∧ y = 4) ∨ (x = 4 ∧ y = 1)) with h | h | h | h | h | h
  · exact JJ_cyc' hk2 3 1 (Or.inl h)
  · exact JJ_cyc' hk2 3 1 (Or.inr (Or.inl h))
  · rw [h.1, h.2]; convert r1 using 3 <;> norm_num
  · rw [h.1, h.2]; convert r1.symm using 3 <;> norm_num
  · rw [h.1, h.2]; convert r2 using 3 <;> norm_num
  · rw [h.1, h.2]; convert r2.symm using 3 <;> norm_num

/-- **Chord theorem, `j = 3`:** `J(k,3)` is complete after `h = (k-1)/2` rounds (odd `k ≥ 7`). -/
theorem chord_three (hk7 : 7 ≤ k) (hko : k % 2 = 1) : JJ k 3 ((k - 1) / 2) = ⊤ := by
  have := Arc_finish (by omega) hko (j := 3) le_rfl rfl (i₀ := 1) (by omega) (by omega)
    (Arc_one_three (by omega))
  rwa [show (k - 2 - 3) / 2 + 2 = (k - 1) / 2 by omega] at this

end Cycbp
