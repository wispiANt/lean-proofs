module

public import FMS1.Cycbp.ChordA
import all FMS1.Cycbp.ChordA

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Cycbp/ChordP.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-
# The chord theorem, part 3: two windows — the invariant Bip, step P, Hub

Paper: `app_chord.tex`, §"Notation" (colours), §"The invariants" (Bip, Hub), §"Step P".
`W_i = [-i, i] ∪ [j-i, j+i]`; colour of `c_x`: `x mod 2` if `x < j/2`, `(x-j+1) mod 2` if `x > j/2`.
Step P coordinates (`N = 2i+1`): `z_p = c_{p-i}` (`p < N`), `z_p = c_{j+p-3i-1}` (`p ≥ N`);
`X = c_{i+1} … c_{j-i-1}` (`α = c_{i+1}`, `β = c_{j-i-1}`); `Y = c_{j+i+1} … c_{k-i-1}`
(`γ = c_{j+i+1}`, `δ = c_{-i-1}`). Certificates are written in `x`-coordinates, window `[-i, k-i-1]`.

Status: see the end of the file.
-/

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

/-- `x ∈ W_i`. -/
def Wm (j i : ℕ) (x : ℤ) : Prop := (-(i : ℤ) ≤ x ∧ x ≤ i) ∨ ((j : ℤ) - i ≤ x ∧ x ≤ j + i)

/-- `c_x c_y` is bichromatic (both coloured, i.e. `2x ≠ j ≠ 2y`, with different colours). -/
def BicP (j : ℕ) (x y : ℤ) : Prop :=
  (((2 * x < j ∧ 2 * y < j) ∨ ((j : ℤ) < 2 * x ∧ (j : ℤ) < 2 * y)) ∧ (x + y) % 2 = 1) ∨
  (((2 * x < j ∧ (j : ℤ) < 2 * y) ∨ ((j : ℤ) < 2 * x ∧ 2 * y < j)) ∧ (x + y + j) % 2 = 0)

/-- The gap pairs of level `l`: `c_l c_{j-l}` and `c_{-l} c_{j+l}`. -/
def Gap (j : ℕ) (l x y : ℤ) : Prop :=
  (x = l ∧ y = j - l) ∨ (y = l ∧ x = j - l) ∨ (x = -l ∧ y = j + l) ∨ (y = -l ∧ x = j + l)

/-- `Bip(i)`: the bichromatic pairs of `W_i`, except the gap pairs of levels `i` and `i - 1`. -/
def Bip (j i : ℕ) (x y : ℤ) : Prop :=
  Wm j i x ∧ Wm j i y ∧ BicP j x y ∧ ¬ Gap j i x y ∧ ¬ Gap j ((i : ℤ) - 1) x y

def HoldsBip (k j i : ℕ) (hk : 0 < k) : Prop :=
  ∀ x y, Bip j i x y → (JJ k j i).Adj (cv hk x) (cv hk y)

theorem adjBip (hk2 : 2 ≤ k) {j i : ℕ} (hj : 0 < j) (hjk : j < k) (H : HoldsBip k j i (by omega))
    {x y : ℤ} (h : Bip j i x y ∨ y = x + 1 ∨ x = y + 1 ∨ y = x + 1 - k ∨ x = y + 1 - k ∨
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

/-- **Round 1 for `j ≥ 4`:** `Bip(1)`. -/
theorem Bip_one (hk5 : 5 ≤ k) {j : ℕ} (hj4 : 4 ≤ j) (hjk : j + 2 ≤ k) : HoldsBip k j 1 (by omega) := by
  have hk2 : 2 ≤ k := by omega
  obtain ⟨r1, r2⟩ := round1 hk5 (j := j) (by omega) hjk
  intro x y hB
  have hB' := hB
  unfold Bip Wm at hB'
  have hx : x = -1 ∨ x = 0 ∨ x = 1 ∨ x = (j : ℤ) - 1 ∨ x = j ∨ x = (j : ℤ) + 1 := by omega
  have hy : y = -1 ∨ y = 0 ∨ y = 1 ∨ y = (j : ℤ) - 1 ∨ y = j ∨ y = (j : ℤ) + 1 := by omega
  unfold Bip BicP Gap at hB
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (exfalso; omega)
    | exact JJ_cyc' hk2 j 1 (by omega)
    | exact r1
    | exact r1.symm
    | exact r2
    | exact r2.symm

/-! ## Step P: certificates (hypothesis `Bip(i)`, `1 ≤ i`, `|X_i| ≥ 1`) -/

section StepP

variable (hk5 : 5 ≤ k) {j i : ℕ} (hi : 1 ≤ i) (hX : 2 * i + 2 ≤ j) (hjh : 2 * j + 1 ≤ k)
  (H : HoldsBip k j i (by omega))

include hk5 hi hX hjh H

/-- `y = z_q` with `q` even. -/
def ZE (j i : ℕ) (y : ℤ) : Prop :=
  (-(i : ℤ) ≤ y ∧ y ≤ i ∧ (y + i) % 2 = 0) ∨ ((j : ℤ) - i ≤ y ∧ y ≤ j + i ∧ (y + i + j + 1) % 2 = 0)

/-- (P1), `α z_0`: `X, ↑[N, 2N-2], ↓[N-2, 1], N-1, 2N-1, Y, 0`. -/
theorem P1_zero :
    (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) + 1)) (cv (by omega) (-(i : ℤ))) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(i : ℤ) + 1, true, j - 2 * i - 1⟩
    [⟨(j : ℤ) - i, true, 2 * i⟩, ⟨(i : ℤ) - 1, false, 2 * i - 1⟩, ⟨(i : ℤ), true, 1⟩,
      ⟨(j : ℤ) + i, true, k - j - 2 * i⟩, ⟨-(i : ℤ), true, 1⟩]
    (-(i : ℤ)) ((i : ℤ) + 1) (-(i : ℤ)) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- (P1), `α z_q`, `2 ≤ q ≤ N-3` (`y = q - i`): `X, ↑[N, 2N-1], Y, ↑[0, q-1], ↓[N-1, q]`. -/
theorem P1_low {y : ℤ} (h0 : 2 - (i : ℤ) ≤ y) (h1 : y ≤ (i : ℤ) - 2) (hp : (y + i) % 2 = 0) :
    (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) + 1)) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(i : ℤ) + 1, true, j - 2 * i - 1⟩
    [⟨(j : ℤ) - i, true, k - j⟩, ⟨-(i : ℤ), true, (y + i).toNat⟩,
      ⟨(i : ℤ), false, (2 * i + 1 - (y + i)).toNat⟩]
    (-(i : ℤ)) ((i : ℤ) + 1) y (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- (P1), `α z_{N+1}`: `X, N, 0, Y⁻, ↓[2N-1, N+2], ↓[N-1, 1], N+1`. -/
theorem P1_N1 :
    (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) + 1)) (cv (by omega) ((j : ℤ) - i + 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(i : ℤ) + 1, true, j - 2 * i - 1⟩
    [⟨(j : ℤ) - i, true, 1⟩, ⟨-(i : ℤ), true, 1⟩, ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩,
      ⟨(j : ℤ) + i, false, 2 * i - 1⟩, ⟨(i : ℤ), false, 2 * i⟩, ⟨(j : ℤ) - i + 1, true, 1⟩]
    (-(i : ℤ)) ((i : ℤ) + 1) ((j : ℤ) - i + 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- (P1), `α z_q`, `N+3 ≤ q ≤ 2N-2` (`y = q + j - 3i - 1`): `X, ↑[N, q-1], ↓[N-1, 0], Y⁻, ↓[2N-1, q]`. -/
theorem P1_high {y : ℤ} (h0 : (j : ℤ) - i + 3 ≤ y) (h1 : y ≤ (j : ℤ) + i - 1)
    (hp : (y + i + j + 1) % 2 = 0) :
    (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) + 1)) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(i : ℤ) + 1, true, j - 2 * i - 1⟩
    [⟨(j : ℤ) - i, true, (y - (j - i)).toNat⟩, ⟨(i : ℤ), false, 2 * i + 1⟩,
      ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩, ⟨(j : ℤ) + i, false, ((j : ℤ) + i - y + 1).toNat⟩]
    (-(i : ℤ)) ((i : ℤ) + 1) y (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- **(P1)**: `α z` for every `z ∈ W_i` of the other colour than `α`. -/
theorem P1 {y : ℤ} (hz : ZE j i y) :
    (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) + 1)) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  unfold ZE at hz
  rcases (by omega : y = -(i : ℤ) ∨ (2 - (i : ℤ) ≤ y ∧ y ≤ (i : ℤ) - 2 ∧ (y + i) % 2 = 0) ∨
      y = (i : ℤ) ∨ y = (j : ℤ) - i + 1 ∨
      ((j : ℤ) - i + 3 ≤ y ∧ y ≤ (j : ℤ) + i - 1 ∧ (y + i + j + 1) % 2 = 0)) with h | h | h | h | h
  · rw [h]; exact P1_zero hk5 hi hX hjh H
  · exact P1_low hk5 hi hX hjh H h.1 h.2.1 h.2.2
  · rw [h]; exact JJ_cyc' hk2 j (i + 1) (Or.inr (Or.inl (by ring)))
  · rw [h]; exact P1_N1 hk5 hi hX hjh H
  · exact P1_high hk5 hi hX hjh H h.1 h.2.1 h.2.2

/-- (P2), `δ z_q`, `2 ≤ q ≤ N-3`: `Y⁻, ↓[2N-1, N], X⁻, ↓[N-1, q+1], ↑[0, q]`. -/
theorem P2_low {y : ℤ} (h0 : 2 - (i : ℤ) ≤ y) (h1 : y ≤ (i : ℤ) - 2) (hp : (y + i) % 2 = 0) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, ((k : ℤ) - 1 - (y + i)).toNat⟩
    [⟨-(i : ℤ), true, (y + i + 1).toNat⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) y (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- (P2), `δ z_{N-1}`: `Y⁻, ↓[2N-1, N+1], ↑[1, N-2], 0, N, X⁻, N-1`. -/
theorem P2_N1 :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) (i : ℤ)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 1⟩
    [⟨1 - (i : ℤ), true, 2 * i - 1⟩, ⟨-(i : ℤ), true, 1⟩, ⟨(j : ℤ) - i, false, j - 2 * i + 1⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) (i : ℤ) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- (P2), `δ z_q`, `N+1 ≤ q ≤ 2N-4`: `Y⁻, ↓[2N-1, q+1], ↑[0, N-1], X, ↑[N, q]`. -/
theorem P2_high {y : ℤ} (h0 : (j : ℤ) - i + 1 ≤ y) (h1 : y ≤ (j : ℤ) + i - 3)
    (hp : (y + i + j + 1) % 2 = 0) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, ((k : ℤ) - i - 1 - y).toNat⟩
    [⟨-(i : ℤ), true, (y + i + 1).toNat⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) y (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- (P2), `δ z_{2N-2}`: `Y⁻, 2N-1, N-1, X, ↑[N, 2N-3], ↑[0, N-2], 2N-2`. -/
theorem P2_top :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) ((j : ℤ) + i - 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(k : ℤ) - i - 1, false, k - j - 2 * i⟩
    [⟨(i : ℤ), true, j - 1⟩, ⟨-(i : ℤ), true, 2 * i⟩, ⟨(j : ℤ) + i - 1, true, 1⟩]
    (-(i : ℤ)) (-(i : ℤ) - 1) ((j : ℤ) + i - 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- **(P2)**: `δ z` for every `z ∈ W_i` of the other colour than `δ` (the colour of `α`). -/
theorem P2 {y : ℤ} (hz : ZE j i y) :
    (JJ k j (i + 1)).Adj (cv (by omega) (-(i : ℤ) - 1)) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  unfold ZE at hz
  rcases (by omega : y = -(i : ℤ) ∨ (2 - (i : ℤ) ≤ y ∧ y ≤ (i : ℤ) - 2 ∧ (y + i) % 2 = 0) ∨
      y = (i : ℤ) ∨ ((j : ℤ) - i + 1 ≤ y ∧ y ≤ (j : ℤ) + i - 3 ∧ (y + i + j + 1) % 2 = 0) ∨
      y = (j : ℤ) + i - 1) with h | h | h | h | h
  · rw [h]; exact JJ_cyc' hk2 j (i + 1) (Or.inl (by ring))
  · exact P2_low hk5 hi hX hjh H h.1 h.2.1 h.2.2
  · rw [h]; exact P2_N1 hk5 hi hX hjh H
  · exact P2_high hk5 hi hX hjh H h.1 h.2.1 h.2.2
  · rw [h]; exact P2_top hk5 hi hX hjh H

/-- **(P3)**, `α γ`: `X, ↑[N, 2N-1], ↓[N-1, 0], Y⁻`. -/
theorem P3 :
    (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) + 1)) (cv (by omega) ((j : ℤ) + i + 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(i : ℤ) + 1, true, j⟩
    [⟨(i : ℤ), false, 2 * i + 1⟩, ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩]
    (-(i : ℤ)) ((i : ℤ) + 1) ((j : ℤ) + i + 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

omit hi in
/-- **(P4)**, `i ≥ 2`, `z_{N-2} z_{N+1}`: `↓[N-2, 0], Y⁻, ↓[2N-1, N+2], N-1, X, N, N+1`. -/
theorem P4a (hi2 : 2 ≤ i) :
    (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) - 1)) (cv (by omega) ((j : ℤ) - i + 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨(i : ℤ) - 1, false, 2 * i⟩
    [⟨(k : ℤ) - i - 1, false, k - j - 2⟩, ⟨(i : ℤ), true, j - 2 * i + 2⟩]
    (-(i : ℤ)) ((i : ℤ) - 1) ((j : ℤ) - i + 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

omit hi in
/-- **(P4)**, `i ≥ 2`, `z_{2N-2} z_1`: `↑[1, N-1], X, ↑[N, 2N-3], 0, Y⁻, 2N-1, 2N-2`. -/
theorem P4b (hi2 : 2 ≤ i) :
    (JJ k j (i + 1)).Adj (cv (by omega) (1 - (i : ℤ))) (cv (by omega) ((j : ℤ) + i - 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := i) ⟨1 - (i : ℤ), true, j + 2 * i - 2⟩
    [⟨-(i : ℤ), true, 1⟩, ⟨(k : ℤ) - i - 1, false, k - j - 2 * i - 1⟩, ⟨(j : ℤ) + i, false, 2⟩]
    (-(i : ℤ)) (1 - (i : ℤ)) ((j : ℤ) + i - 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjBip hk2 (by omega) (by omega) H (by unfold Bip Wm BicP Gap; omega)

/-- (P1) by σ: `β z_q`, `q` odd. -/
theorem P1' {y : ℤ} (hz : ZE j i ((j : ℤ) - y)) :
    (JJ k j (i + 1)).Adj (cv (by omega) ((j : ℤ) - i - 1)) (cv (by omega) y) :=
  JJ_sig' (by omega) (by omega) (i + 1) (P1 hk5 hi hX hjh H hz) (by ring) (by ring)

/-- (P2) by σ: `γ z_q`, `q` odd. -/
theorem P2' {y : ℤ} (hz : ZE j i ((j : ℤ) - y)) :
    (JJ k j (i + 1)).Adj (cv (by omega) ((j : ℤ) + i + 1)) (cv (by omega) y) :=
  JJ_sig' (by omega) (by omega) (i + 1) (P2 hk5 hi hX hjh H hz) (by ring) (by ring)

/-- (P3) by σ: `β δ`. -/
theorem P3' :
    (JJ k j (i + 1)).Adj (cv (by omega) ((j : ℤ) - i - 1)) (cv (by omega) (-(i : ℤ) - 1)) :=
  JJ_sig' (by omega) (by omega) (i + 1) (P3 hk5 hi hX hjh H) (by ring) (by ring)

/-- Pairs inside `W_i` that are bichromatic and not gap pairs of level `i`: in `Bip(i)`, or a gap
pair of level `i - 1` ((P4), or the chord when `i = 1`). -/
theorem P_inner {x y : ℤ} (hx : Wm j i x) (hy : Wm j i y) (hb : BicP j x y) (hg : ¬ Gap j i x y) :
    (JJ k j (i + 1)).Adj (cv (by omega) x) (cv (by omega) y) := by
  have hk2 : 2 ≤ k := by omega
  by_cases hg' : Gap j ((i : ℤ) - 1) x y
  · unfold Gap at hg'
    rcases (by omega : i = 1 ∨ 2 ≤ i) with hi1 | hi2
    · -- the chord
      exact JJ_mono (adjBip hk2 (by omega) (by omega) H (by omega))
    · rcases hg' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · convert P4a hk5 hX hjh H hi2 using 3 <;> ring
      · convert (P4a hk5 hX hjh H hi2).symm using 3 <;> ring
      · convert P4b hk5 hX hjh H hi2 using 3 <;> ring
      · convert (P4b hk5 hX hjh H hi2).symm using 3 <;> ring
  · exact JJ_mono (H x y ⟨hx, hy, hb, hg, hg'⟩)

/-- **Step P, `|X_i| ≥ 2`:** `Bip(i+1)`. -/
theorem stepP (hX3 : 2 * i + 3 ≤ j) : HoldsBip k j (i + 1) (by omega) := by
  have hk2 : 2 ≤ k := by omega
  have hW : ∀ z : ℤ, Wm j (i + 1) z → z = -(i : ℤ) - 1 ∨ z = (i : ℤ) + 1 ∨ z = (j : ℤ) - i - 1 ∨
      z = (j : ℤ) + i + 1 ∨ Wm j i z := by
    intro z hz; unfold Wm at hz ⊢; push_cast at hz; omega
  intro x y hB
  obtain ⟨hWx, hWy, hb, hg1, hg0⟩ := hB
  have e : ((i + 1 : ℕ) : ℤ) - 1 = i := by push_cast; ring
  rw [e] at hg0
  have e' : ((i + 1 : ℕ) : ℤ) = i + 1 := by push_cast; ring
  rw [e'] at hg1
  rcases hW x hWx with hx | hx | hx | hx | hx <;> rcases hW y hWy with hy | hy | hy | hy | hy
  -- x = δ
  · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
  · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
  · rw [hx, hy]; exact (P3' hk5 hi hX hjh H).symm
  · exfalso; rw [hx, hy] at hg1; unfold Gap at hg1; omega
  · rw [hx]; rw [hx] at hb; unfold Wm at hy; unfold BicP at hb
    exact P2 hk5 hi hX hjh H (by unfold ZE; omega)
  -- x = α
  · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
  · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
  · exfalso; rw [hx, hy] at hg1; unfold Gap at hg1; omega
  · rw [hx, hy]; exact P3 hk5 hi hX hjh H
  · rw [hx]; rw [hx] at hb; unfold Wm at hy; unfold BicP at hb
    exact P1 hk5 hi hX hjh H (by unfold ZE; omega)
  -- x = β
  · rw [hx, hy]; exact P3' hk5 hi hX hjh H
  · exfalso; rw [hx, hy] at hg1; unfold Gap at hg1; omega
  · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
  · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
  · rw [hx]; rw [hx] at hb; unfold Wm at hy; unfold BicP at hb
    exact P1' hk5 hi hX hjh H (by unfold ZE; omega)
  -- x = γ
  · exfalso; rw [hx, hy] at hg1; unfold Gap at hg1; omega
  · rw [hx, hy]; exact (P3 hk5 hi hX hjh H).symm
  · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
  · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
  · rw [hx]; rw [hx] at hb; unfold Wm at hy; unfold BicP at hb
    exact P2' hk5 hi hX hjh H (by unfold ZE; omega)
  -- x ∈ W_i
  · rw [hy]; rw [hy] at hb; unfold Wm at hx; unfold BicP at hb
    exact (P2 hk5 hi hX hjh H (by unfold ZE; omega)).symm
  · rw [hy]; rw [hy] at hb; unfold Wm at hx; unfold BicP at hb
    exact (P1 hk5 hi hX hjh H (by unfold ZE; omega)).symm
  · rw [hy]; rw [hy] at hb; unfold Wm at hx; unfold BicP at hb
    exact (P1' hk5 hi hX hjh H (by unfold ZE; omega)).symm
  · rw [hy]; rw [hy] at hb; unfold Wm at hx; unfold BicP at hb
    exact (P2' hk5 hi hX hjh H (by unfold ZE; omega)).symm
  · exact P_inner hk5 hi hX hjh H hx hy hb hg0

end StepP

/-! ## Hub (`j` even, `g = j/2`) -/

/-- `Hub`: every pair `c_g v` with `v ∈ I_g`, and every bichromatic pair of `I_g` except
`c_{g-1} c_{g+1}`, `c_{-g+1} c_{j+g-1}`, `c_{-g} c_{j+g}`. -/
def HubP (j g : ℕ) (x y : ℤ) : Prop :=
  (x = g ∧ y ≠ g ∧ -(g : ℤ) ≤ y ∧ y ≤ j + g) ∨ (y = g ∧ x ≠ g ∧ -(g : ℤ) ≤ x ∧ x ≤ j + g) ∨
  (-(g : ℤ) ≤ x ∧ x ≤ j + g ∧ -(g : ℤ) ≤ y ∧ y ≤ j + g ∧ BicP j x y ∧
    ¬ (x = (g : ℤ) - 1 ∧ y = (g : ℤ) + 1) ∧ ¬ (y = (g : ℤ) - 1 ∧ x = (g : ℤ) + 1) ∧
    ¬ (x = -(g : ℤ) + 1 ∧ y = (j : ℤ) + g - 1) ∧ ¬ (y = -(g : ℤ) + 1 ∧ x = (j : ℤ) + g - 1) ∧
    ¬ (x = -(g : ℤ) ∧ y = (j : ℤ) + g) ∧ ¬ (y = -(g : ℤ) ∧ x = (j : ℤ) + g))

def HoldsHub (k j g : ℕ) (hk : 0 < k) : Prop :=
  ∀ x y, HubP j g x y → (JJ k j g).Adj (cv hk x) (cv hk y)

/-- **Step P, `|X_i| = 1`** (`j = 2i + 2`): `Hub` after round `g = i + 1`. -/
theorem stepP_hub (hk5 : 5 ≤ k) {j i : ℕ} (hi : 1 ≤ i) (hXe : 2 * i + 2 = j) (hjh : 2 * j + 1 ≤ k)
    (H : HoldsBip k j i (by omega)) : HoldsHub k j (i + 1) (by omega) := by
  have hX : 2 * i + 2 ≤ j := hXe.le
  have hk2 : 2 ≤ k := by omega
  -- c_g = α = β is adjacent to all of W_i (by (P1) and (P1)∘σ)
  have hg : ∀ y : ℤ, Wm j i y → (JJ k j (i + 1)).Adj (cv (by omega) ((i : ℤ) + 1)) (cv (by omega) y) := by
    intro y hy
    unfold Wm at hy
    rcases Int.emod_two_eq_zero_or_one (y + i) with h | h
    · rcases hy with hy | hy
      · exact P1 hk5 hi hX hjh H (by unfold ZE; omega)
      · rcases Int.emod_two_eq_zero_or_one (y + i + j + 1) with h' | h'
        · exact P1 hk5 hi hX hjh H (by unfold ZE; omega)
        · have := P1' hk5 hi hX hjh H (y := y) (by unfold ZE; omega)
          rwa [show (j : ℤ) - i - 1 = (i : ℤ) + 1 by omega] at this
    · rcases hy with hy | hy
      · have := P1' hk5 hi hX hjh H (y := y) (by unfold ZE; omega)
        rwa [show (j : ℤ) - i - 1 = (i : ℤ) + 1 by omega] at this
      · rcases Int.emod_two_eq_zero_or_one (y + i + j + 1) with h' | h'
        · exact P1 hk5 hi hX hjh H (by unfold ZE; omega)
        · have := P1' hk5 hi hX hjh H (y := y) (by unfold ZE; omega)
          rwa [show (j : ℤ) - i - 1 = (i : ℤ) + 1 by omega] at this
  have hgγ := P3 hk5 hi hX hjh H
  have hgδ := P3' hk5 hi hX hjh H
  rw [show (j : ℤ) - i - 1 = (i : ℤ) + 1 by omega] at hgδ
  intro x y hP
  have eg : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by push_cast; ring
  unfold HubP at hP
  rw [eg] at hP
  have hW : ∀ z : ℤ, -((i : ℤ) + 1) ≤ z → z ≤ (j : ℤ) + (i + 1) → z = -(i : ℤ) - 1 ∨ z = (i : ℤ) + 1 ∨
      z = (j : ℤ) + i + 1 ∨ Wm j i z := by
    intro z h0 h1; unfold Wm; omega
  rcases hP with ⟨hx, hyg, hy0, hy1⟩ | ⟨hy, hxg, hx0, hx1⟩ |
      ⟨hx0, hx1, hy0, hy1, hb, e1, e2, e3, e4, e5, e6⟩
  · rw [hx]
    rcases hW y hy0 hy1 with h | h | h | h
    · rw [h]; exact hgδ
    · exact absurd h hyg
    · rw [h]; exact hgγ
    · exact hg y h
  · rw [hy]
    rcases hW x hx0 hx1 with h | h | h | h
    · rw [h]; exact hgδ.symm
    · exact absurd h hxg
    · rw [h]; exact hgγ.symm
    · exact (hg x h).symm
  · have hgi : ¬ Gap j i x y := by unfold Gap; omega
    clear e1 e2 e3 e4
    rcases hW x hx0 hx1 with hx | hx | hx | hx <;> rcases hW y hy0 hy1 with hy | hy | hy | hy
    · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
    · exfalso; rw [hy] at hb; unfold BicP at hb; omega
    · exfalso; omega
    · rw [hx]; rw [hx] at hb; unfold Wm at hy; unfold BicP at hb
      exact P2 hk5 hi hX hjh H (by unfold ZE; omega)
    · exfalso; rw [hx] at hb; unfold BicP at hb; omega
    · exfalso; rw [hx] at hb; unfold BicP at hb; omega
    · exfalso; rw [hx] at hb; unfold BicP at hb; omega
    · exfalso; rw [hx] at hb; unfold BicP at hb; omega
    · exfalso; omega
    · exfalso; rw [hy] at hb; unfold BicP at hb; omega
    · exfalso; rw [hx, hy] at hb; unfold BicP at hb; omega
    · rw [hx]; rw [hx] at hb; unfold Wm at hy; unfold BicP at hb
      exact P2' hk5 hi hX hjh H (by unfold ZE; omega)
    · rw [hy]; rw [hy] at hb; unfold Wm at hx; unfold BicP at hb
      exact (P2 hk5 hi hX hjh H (by unfold ZE; omega)).symm
    · exfalso; rw [hy] at hb; unfold BicP at hb; omega
    · rw [hy]; rw [hy] at hb; unfold Wm at hx; unfold BicP at hb
      exact (P2' hk5 hi hX hjh H (by unfold ZE; omega)).symm
    · exact P_inner hk5 hi hX hjh H hx hy hb hgi

/-! ## Odd `j ≥ 5`: from Bip to Arc -/

/-- `Bip(i₀) = Arc(i₀)` for odd `j = 2i₀ + 1` (the gap pair `c_{i₀} c_{i₀+1}` is a cycle edge). -/
theorem Bip_to_Arc (hk5 : 5 ≤ k) {j i : ℕ} (hi0 : 2 * i + 1 = j) (H : HoldsBip k j i (by omega)) :
    HoldsArc k j i (by omega) := by
  have hk2 : 2 ≤ k := by omega
  intro x y hA
  unfold Arc at hA
  by_cases hc : y = x + 1 ∨ x = y + 1
  · rcases hc with hc | hc
    · exact JJ_cyc' hk2 j i (Or.inl hc)
    · exact JJ_cyc' hk2 j i (Or.inr (Or.inl hc))
  exact H x y (by unfold Bip Wm BicP Gap; omega)

/-- The chain of Bip's: `Bip(1) → ⋯ → Bip(i)` while `|X| ≥ 2`. -/
theorem Bip_chain (hk5 : 5 ≤ k) {j : ℕ} (hj4 : 4 ≤ j) (hjh : 2 * j + 1 ≤ k) :
    ∀ t, 2 * (1 + t) + 1 ≤ j → HoldsBip k j (1 + t) (by omega) := by
  intro t
  induction t with
  | zero => intro _; exact Bip_one hk5 hj4 (by omega)
  | succ t ih =>
    intro ht
    exact stepP hk5 (i := 1 + t) (by omega) (by omega) hjh (ih (by omega)) (by omega)

/-- **Chord theorem, odd `j ≥ 5`:** `J(k,j)` is complete after `h - (j-1)/2 + 1` rounds. -/
theorem chord_odd (hk5 : 5 ≤ k) (hko : k % 2 = 1) {j : ℕ} (hj5 : 5 ≤ j) (hjo : j % 2 = 1)
    (hjh : 2 * j + 1 ≤ k) : JJ k j ((k - 1) / 2 - (j - 1) / 2 + 1) = ⊤ := by
  have hB := Bip_chain hk5 (j := j) (by omega) hjh ((j - 1) / 2 - 1) (by omega)
  rw [show 1 + ((j - 1) / 2 - 1) = (j - 1) / 2 by omega] at hB
  have hA := Bip_to_Arc hk5 (i := (j - 1) / 2) (by omega) hB
  have := Arc_finish hk5 hko (by omega) hjo (i₀ := (j - 1) / 2) (by omega) (by omega) hA
  rwa [show (k - 2 - j) / 2 + 2 = (k - 1) / 2 - (j - 1) / 2 + 1 by omega] at this

end Cycbp
