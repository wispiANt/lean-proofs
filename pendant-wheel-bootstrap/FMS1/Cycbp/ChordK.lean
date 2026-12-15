module

public import FMS1.Cycbp.ChordP
import all FMS1.Cycbp.ChordP

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Cycbp/ChordK.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-
# The chord theorem, part 4: `j ≥ 4` even — step K from Hub; the chord theorem assembled

Paper: `app_chord.tex`, §"Step K", §"End of the proof" (upper bound). `g = j/2`, `N = j - 1`.
Coordinates: `z_p = c_{p-g+1}` (`-1 ≤ p ≤ N-1`), `x₀ = c_g`, `z_p = c_{p-g+2}` (`N ≤ p ≤ 2N`);
`L = Y_g = c_{j+g+1} … c_{k-g-1}` from `γ' = c_{j+g+1}` to `δ' = c_{-g-1}`. The linear order
`l_0, …, l_{2N+1} = z_N, …, z_{2N}, z_{-1}, …, z_{N-1}` (with `L` between `l_N` and `l_{N+1}`).
All certificates are written in `x`-coordinates in the window `[-g, k-g-1]`; a run that passes from
`L` to `z_{-1}` is split at the cycle edge `c_{k-g-1} c_{-g}`.

Status: see the end of the file.
-/

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

variable {k : ℕ}

theorem adjHub (hk2 : 2 ≤ k) {j g : ℕ} (H : HoldsHub k j g (by omega))
    {x y : ℤ} (h : HubP j g x y ∨ y = x + 1 ∨ x = y + 1 ∨ y = x + 1 - k ∨ x = y + 1 - k) :
    (JJ k j g).Adj (cv (by omega) x) (cv (by omega) y) := by
  rcases h with h | h | h | h | h
  · exact H x y h
  · exact JJ_cyc' hk2 j g (Or.inl h)
  · exact JJ_cyc' hk2 j g (Or.inr (Or.inl h))
  · exact JJ_cyc' hk2 j g (Or.inr (Or.inr (Or.inl h)))
  · exact JJ_cyc' hk2 j g (Or.inr (Or.inr (Or.inr h)))

section StepK

variable (hk5 : 5 ≤ k) {j g : ℕ} (hg2 : 2 ≤ g) (hj : j = 2 * g) (hjh : 2 * j + 1 ≤ k)
  (H : HoldsHub k j g (by omega))

include hk5 hg2 hj hjh H

/-! ### (K1): pairs of equal colour, `l_a l_{a'}`, `u = pos(l_a)`, `v = pos(l_{a'})` -/

/-- (K1), `a < a'` even, both `≤ N`: `↓[a,0], ↑[a+1,a'-1], x₀, ↓[2N+1,a']`. -/
theorem K1e_i {u v : ℤ} (h0 : (g : ℤ) + 1 ≤ u) (h1 : u < v) (h2 : v ≤ (j : ℤ) + g)
    (pu : (u - g - 1) % 2 = 0) (pv : (v - g - 1) % 2 = 0) :
    (JJ k j (g + 1)).Adj (cv (by omega) u) (cv (by omega) v) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨u, false, (u - g).toNat⟩
    [⟨u + 1, true, (v - u - 1).toNat⟩, ⟨(g : ℤ), true, 1⟩, ⟨(g : ℤ) - 1, false, 2 * g⟩,
      ⟨(k : ℤ) - g - 1, false, ((k : ℤ) - g - v).toNat⟩]
    (-(g : ℤ)) u v (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_ (by blk_tac) (by blk_tac)
  jumps <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

/-- (K1), `a ≤ N < a'`, both even, `a' ≠ N+1`. -/
theorem K1e_ii {u v : ℤ} (h0 : (g : ℤ) + 1 ≤ u) (h1 : u ≤ (j : ℤ) + g) (h2 : 2 - (g : ℤ) ≤ v)
    (h3 : v ≤ (g : ℤ) - 1) (pu : (u - g - 1) % 2 = 0) (pv : (v + g) % 2 = 0) :
    (JJ k j (g + 1)).Adj (cv (by omega) u) (cv (by omega) v) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨u, false, (u - g).toNat⟩
    [⟨u + 1, true, ((k : ℤ) - g - 1 - u).toNat⟩, ⟨-(g : ℤ), true, (v + g).toNat⟩, ⟨(g : ℤ), true, 1⟩,
      ⟨(g : ℤ) - 1, false, ((g : ℤ) - v).toNat⟩]
    (-(g : ℤ)) u v (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_ (by blk_tac) (by blk_tac)
  jumps <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

/-- (K1), `N+1 ≤ a < a'`, both even. -/
theorem K1e_iii {u v : ℤ} (h0 : -(g : ℤ) ≤ u) (h1 : u < v) (h2 : v ≤ (g : ℤ) - 1)
    (pu : (u + g) % 2 = 0) (pv : (v + g) % 2 = 0) :
    (JJ k j (g + 1)).Adj (cv (by omega) u) (cv (by omega) v) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨u, false, (u + g + 1).toNat⟩
    [⟨(k : ℤ) - g - 1, false, k - 2 * g - 1⟩, ⟨u + 1, true, (v - u - 1).toNat⟩, ⟨(g : ℤ), true, 1⟩,
      ⟨(g : ℤ) - 1, false, ((g : ℤ) - v).toNat⟩]
    (-(g : ℤ)) u v (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_ (by blk_tac) (by blk_tac)
  jumps <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

/-- (K1), `a < a'` odd, both `≤ N`: `↑[a',2N+1], ↓[a'-1,a+1], x₀, ↑[0,a]`. -/
theorem K1o_i {u v : ℤ} (h0 : (g : ℤ) + 1 ≤ u) (h1 : u < v) (h2 : v ≤ (j : ℤ) + g)
    (pu : (u - g) % 2 = 0) (pv : (v - g) % 2 = 0) :
    (JJ k j (g + 1)).Adj (cv (by omega) v) (cv (by omega) u) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨v, true, ((k : ℤ) - g - v).toNat⟩
    [⟨-(g : ℤ), true, 2 * g⟩, ⟨v - 1, false, (v - u - 1).toNat⟩, ⟨(g : ℤ), true, 1⟩,
      ⟨(g : ℤ) + 1, true, (u - g).toNat⟩]
    (-(g : ℤ)) v u (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_ (by blk_tac) (by blk_tac)
  jumps <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

/-- (K1), `a ≤ N-2 < N+2 ≤ a'`, both odd. -/
theorem K1o_ii {u v : ℤ} (h0 : (g : ℤ) + 1 ≤ u) (h1 : u ≤ (j : ℤ) + g - 1) (h2 : 1 - (g : ℤ) ≤ v)
    (h3 : v ≤ (g : ℤ) - 1) (pu : (u - g) % 2 = 0) (pv : (v + g) % 2 = 1) :
    (JJ k j (g + 1)).Adj (cv (by omega) v) (cv (by omega) u) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨v, true, ((g : ℤ) - v).toNat⟩
    [⟨v - 1, false, (v + g).toNat⟩, ⟨(k : ℤ) - g - 1, false, ((k : ℤ) - g - 1 - u).toNat⟩,
      ⟨(g : ℤ), true, 1⟩, ⟨(g : ℤ) + 1, true, (u - g).toNat⟩]
    (-(g : ℤ)) v u (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_ (by blk_tac) (by blk_tac)
  jumps <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

/-- (K1), `N+2 ≤ a < a'`, both odd. -/
theorem K1o_iii {u v : ℤ} (h0 : 1 - (g : ℤ) ≤ u) (h1 : u < v) (h2 : v ≤ (g : ℤ) - 1)
    (pu : (u + g) % 2 = 1) (pv : (v + g) % 2 = 1) :
    (JJ k j (g + 1)).Adj (cv (by omega) v) (cv (by omega) u) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨v, true, ((g : ℤ) - v).toNat⟩
    [⟨v - 1, false, (v - u - 1).toNat⟩, ⟨(g : ℤ), true, 1⟩, ⟨(g : ℤ) + 1, true, k - 2 * g - 1⟩,
      ⟨-(g : ℤ), true, (u + g + 1).toNat⟩]
    (-(g : ℤ)) v u (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_ (by blk_tac) (by blk_tac)
  jumps <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

/-- (K1), `a' = N+1`: `z_{-1} z_q`, `q` odd, `N ≤ q ≤ 2N-1`:
`-1, L⁻, ↓[2N, q+1], x₀, ↓[N-1, 0], ↑[N, q]`. -/
theorem K1N {w : ℤ} (h0 : (g : ℤ) + 1 ≤ w) (h1 : w ≤ (j : ℤ) + g - 1) (pw : (w - g) % 2 = 1) :
    (JJ k j (g + 1)).Adj (cv (by omega) (-(g : ℤ))) (cv (by omega) w) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨-(g : ℤ), true, 1⟩
    [⟨(k : ℤ) - g - 1, false, ((k : ℤ) - g - 1 - w).toNat⟩, ⟨(g : ℤ), true, 1⟩,
      ⟨(g : ℤ) - 1, false, 2 * g - 1⟩, ⟨(g : ℤ) + 1, true, (w - g).toNat⟩]
    (-(g : ℤ)) (-(g : ℤ)) w (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_ (by blk_tac)
    (by blk_tac)
  jumps <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

/-- (K2), `z_{N-1} z_N`: `↓[N-1, -1], L⁻, ↓[2N, N+1], x₀, N`. -/
theorem K2a :
    (JJ k j (g + 1)).Adj (cv (by omega) ((g : ℤ) - 1)) (cv (by omega) ((g : ℤ) + 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨(g : ℤ) - 1, false, 2 * g⟩
    [⟨(k : ℤ) - g - 1, false, k - 2 * g - 2⟩, ⟨(g : ℤ), true, 2⟩]
    (-(g : ℤ)) ((g : ℤ) - 1) ((g : ℤ) + 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

/-- (K2), `z_0 z_{2N-1}`: `↑[0, N-1], x₀, -1, L⁻, 2N, ↑[N, 2N-1]`. -/
theorem K2b :
    (JJ k j (g + 1)).Adj (cv (by omega) (1 - (g : ℤ))) (cv (by omega) ((j : ℤ) + g - 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨1 - (g : ℤ), true, 2 * g⟩
    [⟨-(g : ℤ), true, 1⟩, ⟨(k : ℤ) - g - 1, false, k - 4 * g⟩, ⟨(g : ℤ) + 1, true, j - 1⟩]
    (-(g : ℤ)) (1 - (g : ℤ)) ((j : ℤ) + g - 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

/-! ### (K3), `|Y_g| ≥ 2`: `δ' v` -/

section K3

variable (hY : 2 * j + 3 ≤ k)
include hY

theorem K3a :
    (JJ k j (g + 1)).Adj (cv (by omega) (-(g : ℤ) - 1)) (cv (by omega) ((j : ℤ) + g - 1)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨(k : ℤ) - g - 1, false, k - 4 * g⟩
    [⟨(g : ℤ), true, j - 1⟩, ⟨-(g : ℤ), true, 2 * g⟩, ⟨(j : ℤ) + g - 1, true, 1⟩]
    (-(g : ℤ)) (-(g : ℤ) - 1) ((j : ℤ) + g - 1) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

theorem K3b {w : ℤ} (h0 : (g : ℤ) + 2 ≤ w) (h1 : w ≤ (j : ℤ) + g - 2) (pw : (w - g) % 2 = 0) :
    (JJ k j (g + 1)).Adj (cv (by omega) (-(g : ℤ) - 1)) (cv (by omega) w) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨(k : ℤ) - g - 1, false, ((k : ℤ) - g - 1 - w).toNat⟩
    [⟨(g : ℤ) - 1, false, 2 * g⟩, ⟨(g : ℤ), true, (w - g + 1).toNat⟩]
    (-(g : ℤ)) (-(g : ℤ) - 1) w (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

theorem K3c {w : ℤ} (h0 : (g : ℤ) + 1 ≤ w) (h1 : w ≤ (j : ℤ) + g - 3) (pw : (w - g) % 2 = 1) :
    (JJ k j (g + 1)).Adj (cv (by omega) (-(g : ℤ) - 1)) (cv (by omega) w) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨(k : ℤ) - g - 1, false, ((k : ℤ) - g - 1 - w).toNat⟩
    [⟨-(g : ℤ), true, (w + g + 1).toNat⟩]
    (-(g : ℤ)) (-(g : ℤ) - 1) w (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

theorem K3d {w : ℤ} (h0 : 2 - (g : ℤ) ≤ w) (h1 : w ≤ (g : ℤ) - 2) (pw : (w + g) % 2 = 0) :
    (JJ k j (g + 1)).Adj (cv (by omega) (-(g : ℤ) - 1)) (cv (by omega) w) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨(k : ℤ) - g - 1, false, k - 2 * g - 1⟩
    [⟨(g : ℤ), false, ((g : ℤ) - w).toNat⟩, ⟨-(g : ℤ), true, (w + g + 1).toNat⟩]
    (-(g : ℤ)) (-(g : ℤ) - 1) w (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

theorem K3e {w : ℤ} (h0 : 1 - (g : ℤ) ≤ w) (h1 : w ≤ (g : ℤ) - 1) (pw : (w + g) % 2 = 1) :
    (JJ k j (g + 1)).Adj (cv (by omega) (-(g : ℤ) - 1)) (cv (by omega) w) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨(k : ℤ) - g - 1, false, k - 2 * g - 1⟩
    [⟨(g : ℤ), true, 1⟩, ⟨-(g : ℤ), true, (w + g).toNat⟩, ⟨(g : ℤ) - 1, false, ((g : ℤ) - w).toNat⟩]
    (-(g : ℤ)) (-(g : ℤ) - 1) w (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

theorem K3f :
    (JJ k j (g + 1)).Adj (cv (by omega) (-(g : ℤ) - 1)) (cv (by omega) (g : ℤ)) := by
  have hk2 : 2 ≤ k := by omega
  refine JJ_blocks hk2 (i := g) ⟨(k : ℤ) - g - 1, false, k - 2 * g - 1⟩
    [⟨(g : ℤ) - 3, false, 2 * g - 2⟩, ⟨(g : ℤ) - 1, false, 2⟩, ⟨(g : ℤ), true, 1⟩]
    (-(g : ℤ)) (-(g : ℤ) - 1) (g : ℤ) (by blk_tac) (by blk_tac) (by blk_tac) (by blk_tac) ?_
    (by blk_tac) (by blk_tac)
  jumps <;> exact adjHub hk2 H (by unfold HubP BicP; omega)

/-- **(K3)**: `δ' v` for every `v ∈ [-g, j+g-1]`. -/
theorem K3 {v : ℤ} (h0 : -(g : ℤ) ≤ v) (h1 : v ≤ (j : ℤ) + g - 1) :
    (JJ k j (g + 1)).Adj (cv (by omega) (-(g : ℤ) - 1)) (cv (by omega) v) := by
  have hk2 : 2 ≤ k := by omega
  rcases (by omega : v = -(g : ℤ) ∨ v = (g : ℤ) ∨ v = (j : ℤ) + g - 1 ∨
      ((g : ℤ) + 2 ≤ v ∧ v ≤ (j : ℤ) + g - 2 ∧ (v - g) % 2 = 0) ∨
      ((g : ℤ) + 1 ≤ v ∧ v ≤ (j : ℤ) + g - 3 ∧ (v - g) % 2 = 1) ∨
      (2 - (g : ℤ) ≤ v ∧ v ≤ (g : ℤ) - 2 ∧ (v + g) % 2 = 0) ∨
      (1 - (g : ℤ) ≤ v ∧ v ≤ (g : ℤ) - 1 ∧ (v + g) % 2 = 1)) with h | h | h | h | h | h | h
  · exact JJ_cyc' hk2 j (g + 1) (Or.inl (by omega))
  · rw [h]; exact K3f hk5 hg2 hj hjh H hY
  · rw [h]; exact K3a hk5 hg2 hj hjh H hY
  · exact K3b hk5 hg2 hj hjh H hY h.1 h.2.1 h.2.2
  · exact K3c hk5 hg2 hj hjh H hY h.1 h.2.1 h.2.2
  · exact K3d hk5 hg2 hj hjh H hY h.1 h.2.1 h.2.2
  · exact K3e hk5 hg2 hj hjh H hY h.1 h.2.1 h.2.2

end K3

/-- **(K1)**, ordered: `x < y` of equal colour in `I_g \ {x₀}`. -/
theorem K1lt {x y : ℤ} (hx0 : -(g : ℤ) ≤ x) (hy1 : y ≤ (j : ℤ) + g) (hxg : x ≠ g) (hyg : y ≠ g)
    (hlt : x < y) (hb : ¬ BicP j x y) :
    (JJ k j (g + 1)).Adj (cv (by omega) x) (cv (by omega) y) := by
  have hjk : j < k := by omega
  unfold BicP at hb
  rcases (by omega : (g : ℤ) + 1 ≤ x ∨ y ≤ (g : ℤ) - 1 ∨ (x ≤ (g : ℤ) - 1 ∧ (g : ℤ) + 1 ≤ y)) with
    hs | hs | hs
  · have hp : (x + y) % 2 = 0 := by omega
    clear hb
    rcases Int.emod_two_eq_zero_or_one (x - g) with h | h
    · exact (K1o_i hk5 hg2 hj hjh H hs hlt hy1 h (by omega)).symm
    · exact K1e_i hk5 hg2 hj hjh H hs hlt hy1 (by omega) (by omega)
  · have hp : (x + y) % 2 = 0 := by omega
    clear hb
    rcases Int.emod_two_eq_zero_or_one (x + g) with h | h
    · exact K1e_iii hk5 hg2 hj hjh H hx0 hlt hs h (by omega)
    · exact (K1o_iii hk5 hg2 hj hjh H (by omega) hlt hs h (by omega)).symm
  · have hp : (x + y) % 2 = 1 := by omega
    clear hb
    rcases Int.emod_two_eq_zero_or_one (y - g) with h | h
    · -- `a` odd
      by_cases hy : y = (j : ℤ) + g
      · rw [hy]
        exact (JJ_sig' (by omega) hjk (g + 1) (K1N hk5 hg2 hj hjh H (w := (j : ℤ) - x) (by omega)
          (by omega) (by omega)) (by ring) (by ring)).symm
      · exact K1o_ii hk5 hg2 hj hjh H hs.2 (by omega) (by omega) hs.1 h (by omega)
    · -- `a` even
      by_cases hx : x = -(g : ℤ)
      · rw [hx]; exact K1N hk5 hg2 hj hjh H hs.2 (by omega) h
      · exact (K1e_ii hk5 hg2 hj hjh H hs.2 hy1 (by omega) hs.1 (by omega) (by omega)).symm

/-- **(K1)**: every pair of equal colour in `I_g \ {x₀}`. -/
theorem K1 {x y : ℤ} (hx0 : -(g : ℤ) ≤ x) (hx1 : x ≤ (j : ℤ) + g) (hy0 : -(g : ℤ) ≤ y)
    (hy1 : y ≤ (j : ℤ) + g) (hxg : x ≠ g) (hyg : y ≠ g) (hxy : x ≠ y) (hb : ¬ BicP j x y) :
    (JJ k j (g + 1)).Adj (cv (by omega) x) (cv (by omega) y) := by
  rcases (by omega : x < y ∨ y < x) with hlt | hlt
  · exact K1lt hk5 hg2 hj hjh H hx0 hy1 hxg hyg hlt hb
  · refine (K1lt hk5 hg2 hj hjh H hy0 hx1 hyg hxg hlt ?_).symm
    intro hb'; apply hb; unfold BicP at hb' ⊢; omega

/-- Every pair of `I_g = [-g, j+g]` other than `c_{-g} c_{j+g}` is an edge of `J_{g+1}`. -/
theorem K_arc {x y : ℤ} (hx0 : -(g : ℤ) ≤ x) (hx1 : x ≤ (j : ℤ) + g) (hy0 : -(g : ℤ) ≤ y)
    (hy1 : y ≤ (j : ℤ) + g) (hxy : x ≠ y) (n1 : ¬ (x = -(g : ℤ) ∧ y = (j : ℤ) + g))
    (n2 : ¬ (y = -(g : ℤ) ∧ x = (j : ℤ) + g)) :
    (JJ k j (g + 1)).Adj (cv (by omega) x) (cv (by omega) y) := by
  by_cases hxg : x = g
  · exact JJ_mono (H x y (Or.inl ⟨hxg, by omega, hy0, hy1⟩))
  by_cases hyg : y = g
  · exact JJ_mono (H x y (Or.inr (Or.inl ⟨hyg, by omega, hx0, hx1⟩)))
  by_cases hb : BicP j x y
  · by_cases e : (x = (g : ℤ) - 1 ∧ y = (g : ℤ) + 1) ∨ (y = (g : ℤ) - 1 ∧ x = (g : ℤ) + 1) ∨
        (x = 1 - (g : ℤ) ∧ y = (j : ℤ) + g - 1) ∨ (y = 1 - (g : ℤ) ∧ x = (j : ℤ) + g - 1)
    swap
    · exact JJ_mono (H x y (Or.inr (Or.inr ⟨hx0, hx1, hy0, hy1, hb, by omega, by omega, by omega,
        by omega, by omega, by omega⟩)))
    rcases e with h | h | h | h
    · rw [h.1, h.2]; exact K2a hk5 hg2 hj hjh H
    · rw [h.1, h.2]; exact (K2a hk5 hg2 hj hjh H).symm
    · rw [h.1, h.2]; exact K2b hk5 hg2 hj hjh H
    · rw [h.1, h.2]; exact (K2b hk5 hg2 hj hjh H).symm
  · exact K1 hk5 hg2 hj hjh H hx0 hx1 hy0 hy1 hxg hyg hxy hb

/-- **Step K, `|Y_g| = 0`** (`k = 2j + 1`): `J_{g+1}` is complete. -/
theorem stepK_top (hk : k = 2 * j + 1) : JJ k j (g + 1) = ⊤ := by
  have hk0 : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  ext a b
  simp only [top_adj]
  refine ⟨fun h => (JJ k j (g + 1)).ne_of_adj h, fun hab => ?_⟩
  obtain ⟨x, hx0, hx1, rfl⟩ := exists_cv hk0 a (-(g : ℤ))
  obtain ⟨y, hy0, hy1, rfl⟩ := exists_cv hk0 b (-(g : ℤ))
  have hxy : x ≠ y := fun e => hab (by rw [e])
  by_cases h1 : x = -(g : ℤ) ∧ y = (j : ℤ) + g
  · rw [h1.1, h1.2]; exact JJ_cyc' hk2 j (g + 1) (Or.inr (Or.inr (Or.inr (by omega))))
  by_cases h2 : y = -(g : ℤ) ∧ x = (j : ℤ) + g
  · rw [h2.1, h2.2]; exact JJ_cyc' hk2 j (g + 1) (Or.inr (Or.inr (Or.inl (by omega))))
  exact K_arc hk5 hg2 hj hjh H (by omega) (by omega) (by omega) (by omega) hxy h1 h2

/-- **Step K, `|Y_g| ≥ 2`:** `Cl(g+1)`. -/
theorem stepK_cl (hY : 2 * j + 3 ≤ k) : HoldsCl k j (g + 1) (by omega) := by
  have hk2 : 2 ≤ k := by omega
  have hjk : j < k := by omega
  -- γ' v by σ
  have hγ : ∀ v : ℤ, 1 - (g : ℤ) ≤ v → v ≤ (j : ℤ) + g →
      (JJ k j (g + 1)).Adj (cv (by omega) ((j : ℤ) + g + 1)) (cv (by omega) v) := fun v h0 h1 =>
    JJ_sig' (by omega) hjk (g + 1) (K3 hk5 hg2 hj hjh H hY (v := (j : ℤ) - v) (by omega) (by omega))
      (by ring) (by ring)
  intro x y hC
  unfold Cl at hC
  push_cast at hC
  rcases (by omega : x = -(g : ℤ) - 1 ∨ x = (j : ℤ) + g + 1 ∨ (-(g : ℤ) ≤ x ∧ x ≤ (j : ℤ) + g)) with
    hx | hx | hx <;>
  rcases (by omega : y = -(g : ℤ) - 1 ∨ y = (j : ℤ) + g + 1 ∨ (-(g : ℤ) ≤ y ∧ y ≤ (j : ℤ) + g)) with
    hy | hy | hy
  · omega
  · omega
  · rw [hx]; exact K3 hk5 hg2 hj hjh H hY hy.1 (by omega)
  · omega
  · omega
  · rw [hx]; exact hγ y (by omega) hy.2
  · rw [hy]; exact (K3 hk5 hg2 hj hjh H hY hx.1 (by omega)).symm
  · rw [hy]; exact (hγ x (by omega) hx.2).symm
  · exact K_arc hk5 hg2 hj hjh H hx.1 hx.2 hy.1 hy.2 (by omega) (by omega) (by omega)

end StepK

/-! ## The chord theorem -/

/-- **Chord theorem, even `j ≥ 4`.** -/
theorem chord_even (hk5 : 5 ≤ k) (hko : k % 2 = 1) {j : ℕ} (hj4 : 4 ≤ j) (hje : j % 2 = 0)
    (hjh : 2 * j + 1 ≤ k) : JJ k j ((k - 1) / 2 - j / 2 + 1) = ⊤ := by
  have hB := Bip_chain hk5 (j := j) hj4 hjh (j / 2 - 2) (by omega)
  rw [show 1 + (j / 2 - 2) = j / 2 - 1 by omega] at hB
  have hH := stepP_hub hk5 (i := j / 2 - 1) (by omega) (by omega) hjh hB
  rw [show j / 2 - 1 + 1 = j / 2 by omega] at hH
  rcases (by omega : k = 2 * j + 1 ∨ 2 * j + 3 ≤ k) with hk | hk
  · have := stepK_top hk5 (g := j / 2) (by omega) (by omega) hjh hH hk
    rwa [show j / 2 + 1 = (k - 1) / 2 - j / 2 + 1 by omega] at this
  · have hC := stepK_cl hk5 (g := j / 2) (by omega) (by omega) hjh hH hk
    have := Cl_finish hk5 hko (by omega) hje (i₀ := j / 2 + 1) (by omega) (by omega) hC
    rwa [show (k - 1 - j) / 2 + 1 = (k - 1) / 2 - j / 2 + 1 by omega] at this

/-- **Chord theorem (upper bound).** For odd `k ≥ 5`, `h = (k-1)/2` and `2 ≤ j ≤ h`, the graph after
`h - ⌊j/2⌋ + 1` rounds of the process on `J(k,j)` is complete. -/
theorem chord_theorem (hk5 : 5 ≤ k) (hko : k % 2 = 1) {j : ℕ} (hj2 : 2 ≤ j) (hjh : j ≤ (k - 1) / 2) :
    JJ k j ((k - 1) / 2 - j / 2 + 1) = ⊤ := by
  rcases (by omega : j = 2 ∨ j = 3 ∨ (5 ≤ j ∧ j % 2 = 1) ∨ (4 ≤ j ∧ j % 2 = 0)) with h | h | h | h
  · subst h
    have := chord_two hk5 hko
    rwa [show (k - 1) / 2 - 2 / 2 + 1 = (k - 1) / 2 by omega]
  · subst h
    have := chord_three (by omega) hko
    rwa [show (k - 1) / 2 - 3 / 2 + 1 = (k - 1) / 2 by omega]
  · have := chord_odd hk5 hko h.1 h.2 (by omega)
    rwa [show (k - 1) / 2 - (j - 1) / 2 + 1 = (k - 1) / 2 - j / 2 + 1 by omega] at this
  · exact chord_even hk5 hko h.1 h.2 (by omega)

/-- In particular `J(k,j)` is complete after `h` rounds. -/
theorem chord_le_h (hk5 : 5 ≤ k) (hko : k % 2 = 1) {j : ℕ} (hj2 : 2 ≤ j) (hjh : j ≤ (k - 1) / 2) :
    JJ k j ((k - 1) / 2) = ⊤ := by
  have h := proc_mono k (Jg k j) (show (k - 1) / 2 - j / 2 + 1 ≤ (k - 1) / 2 by omega)
  have e := chord_theorem hk5 hko hj2 hjh
  unfold JJ at e ⊢
  rw [e] at h
  exact top_le_iff.mp h

end Cycbp
