module

public import FMS1.Support.Even.RE
import all FMS1.Support.Even.RE
public import FMS1.Support.Even.Upper.Short
import all FMS1.Support.Even.Upper.Short
public import FMS1.Support.Even.Upper.NonBip.ExistsFold
import all FMS1.Support.Even.Upper.NonBip.ExistsFold
public import FMS1.Support.Even.Upper.NonBip.FoldCard
import all FMS1.Support.Even.Upper.NonBip.FoldCard
public import FMS1.Support.Even.Upper.NonBip.MidWalk
import all FMS1.Support.Even.Upper.NonBip.MidWalk
public import FMS1.Support.Even.Upper.NonBip.LongWalk
import all FMS1.Support.Even.Upper.NonBip.LongWalk
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper/NonBip.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Support `evu.nonbip`: Theorem 4.2(iii) (even `k`, non-bipartite)

For `n` large: in a connected, non-bipartite, not `C_k`-stable graph on at least `k+1` and at most `n`
vertices, any two distinct vertices are adjacent at time `rE n k`.
-/

namespace Cycbp

/-- For `n ≥ (k-1)^T` (with `T ≥ 2`), `T ≤ rE n k`. -/
theorem nonBip_T_le_rE {k n T : ℕ} (hk : 4 ≤ k) (hT : 2 ≤ T) (hn : (k - 1) ^ T ≤ n) :
    T ≤ rE n k := by
  have hb : 1 < k - 1 := by omega
  obtain ⟨S, rfl⟩ : ∃ S, T = S + 1 := ⟨T - 1, by omega⟩
  have hB : k - 1 ≤ (k - 1) ^ S := by
    calc k - 1 = (k - 1) ^ 1 := (pow_one _).symm
      _ ≤ (k - 1) ^ S := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow : (k - 1) ^ (S + 1) = (k - 1) ^ S * (k - 1) := pow_succ _ _
  have h3 : 3 * (k - 1) ^ S ≤ n := by
    have : (k - 1) ^ S * 3 ≤ (k - 1) ^ S * (k - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hk2 : 4 * k ≤ k ^ 2 := by nlinarith
  have hlt : (k - 1) ^ S < 2 * n + k ^ 2 - 5 * k := by omega
  have := (Nat.lt_clog_iff_pow_lt hb).mpr hlt
  unfold rE
  omega

/-- `2k³ ≤ (k-1)^j` for `j ≥ 5`. -/
theorem nonBip_cube_le {k j : ℕ} (hk : 4 ≤ k) (hj : 5 ≤ j) : 2 * k ^ 3 ≤ (k - 1) ^ j := by
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 4 := ⟨k - 4, by omega⟩
  have h5 : 2 * (a + 4) ^ 3 ≤ (a + 4 - 1) ^ 5 := by
    rw [show a + 4 - 1 = a + 3 by omega]
    have : 2 * (a + 4) ^ 3 + (a ^ 5 + 15 * a ^ 4 + 88 * a ^ 3 + 246 * a ^ 2 + 309 * a + 115) =
        (a + 3) ^ 5 := by ring
    omega
  exact le_trans h5 (Nat.pow_le_pow_right (by omega) hj)

theorem adj_rE_nonbip (k : ℕ) (hk : 4 ≤ k) (heven : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V ≤ n → G.Connected → k + 1 ≤ Fintype.card V → 0 < runTime k G →
      ¬ G.Colorable 2 → ∀ x y : V, x ≠ y → (proc k G (rE n k)).Adj x y := by
  set A := k + 4 * (k - 1) ^ 2 + 2 with hA
  set T := 2 + A ^ 2 with hT
  have hA6 : 6 ≤ A := by omega
  have hAA : A ≤ A ^ 2 := Nat.le_self_pow (by norm_num) A
  have hT8 : 8 ≤ T := by omega
  refine ⟨(k - 1) ^ T, fun n hn V _ G hcardn hconn hcard hτ hnb x y hxy => ?_⟩
  have hb : 1 < k - 1 := by omega
  have hTr : T ≤ rE n k := nonBip_T_le_rE hk (by omega) hn
  set r := rE n k with hr
  have hn2 : 2 ≤ n := by
    have : k - 1 ≤ (k - 1) ^ T := by
      calc k - 1 = (k - 1) ^ 1 := (pow_one _).symm
        _ ≤ (k - 1) ^ T := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  -- (ii) 2n + k² − 5k ≤ b^r in ℤ
  have hclog : 2 * n + k ^ 2 - 5 * k ≤ (k - 1) ^ r := Nat.le_pow_clog hb _
  have hclogZ : 2 * (n : ℤ) + (k : ℤ) ^ 2 - 5 * (k : ℤ) ≤ ((k : ℤ) - 1) ^ r := by
    rw [← rE_arg_cast hk hn2]
    have : (((k - 1) ^ r : ℕ) : ℤ) = ((k : ℤ) - 1) ^ r := by
      push_cast [show 1 ≤ k by omega]; ring
    rw [← this]
    exact_mod_cast hclog
  -- (iii) 2k³ ≤ b^(r−1)
  have hi0 : 2 * k ^ 3 ≤ (k - 1) ^ (r - 1) := nonBip_cube_le hk (by omega)
  obtain ⟨u, L, c, hf, hodd, hcL, hL, hends⟩ := exists_foldWalk hconn hnb hxy
  have hne : u 0 ≠ u L := by
    rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]; exact hxy
    · rw [h0, h1]; exact hxy.symm
  suffices hmain : (proc k G r).Adj (u 0) (u L) by
    rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1] at hmain; exact hmain
    · rw [h0, h1] at hmain; exact hmain.symm
  by_cases hshort : L < 4 * (k - 1) ^ 2
  · obtain ⟨w, hw⟩ := hf.walk.exists_walk
    have h := adj_of_short_oddWalk hk heven hconn hcard hτ hne w (by rw [hw]; exact hodd)
      (L := 4 * (k - 1) ^ 2) (by rw [hw]; omega)
    exact proc_mono k G hTr h
  push Not at hshort
  by_cases hmid : L + k ^ 3 ≤ (k - 1) ^ r
  · exact hf.midwalk hk heven hodd hcL hL hne hshort (by omega) hmid
  push Not at hmid
  have hb2 : 9 ≤ (k - 1) ^ 2 := by
    have : 3 ^ 2 ≤ (k - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  obtain ⟨hc1, hc2⟩ := hf.card_arms hcL hL (by omega) hne
  have hcn : (c : ℤ) + 2 ≤ n := by exact_mod_cast (le_trans hc1 hcardn)
  have hcn' : (L : ℤ) - c + 2 ≤ n := by
    have : L - c + 2 ≤ n := le_trans hc2 hcardn
    have h' : ((L - c + 2 : ℕ) : ℤ) ≤ n := by exact_mod_cast this
    push_cast [show c ≤ L by omega] at h'
    exact h'
  exact hf.longwalk hk heven hodd hcL hL hne hi0 hmid (by linarith) (by linarith)

end Cycbp
