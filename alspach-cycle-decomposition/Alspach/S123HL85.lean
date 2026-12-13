module

public import Alspach.S123HL84
public import Alspach.S123HSplice0

@[expose] public section

/-!
# V Lemma 85 (arXiv:1204.3709 §6.2, p. 50-51), for `k ≥ 6`

`J_n → M, k, nH` with the separation condition for every `n ≥ 6`, `6 ≤ k`, `n - 5 ≤ k ≤ n` and
`M` of 3s, 4s and 5s with `ΣM = 2n - k`. (V's `k ∈ {3, 4, 5}` comes from SOF, V Lemma 50; for
`n - 5 ≤ k` it only concerns `n ≤ 10`, and the S123H plan takes it at the circulant level in
Lemma 9.)

* `n ≤ 32`: `lemma84`.
* Case 1 (`M ≠ 3^odd`, `n ≥ 33`): `route_sound`; the route condition is one `omega`.
* Case 2b (`M = 3^i`, `i` odd, `1 ≤ n - k ≤ 5`): `L_{n-4} → 3^{i-1}, (k-2)⁺` and `Q_4 → 3, 2⁺`
  (`concatQ`). The `L` decompositions are chains: bases `L_4 → 3², 5⁺`, `L_3 → 3², 3⁺`,
  `L_2 → 3², 1⁺` (the last two from V Table 19), then `P_5 → 3², 4⁺` (0-2 times) and `P_6 → 3², 6⁺`.
  This also covers V's special case `(34, 29, 3^13)` (no table row used).
* Case 2a (`n = k`): V's construction, as `L_4 → 3², 5⁺` + `P_6^p` + `Q_5 → 3, 4⁺` with the
  `k`-path through vertex `5` (`concatP0`, `concatQ0`).
-/

namespace Alspach.JFW.S123H

open Alspach.JFW Alspach.JFW.Sof3

/-! ## New pieces (`L_4` found by computer search; the `Q_5` piece is V's Case 2a end, shifted) -/

/-- `L_4 → 3², 5⁺, 3H` with the `5`-path avoiding `0`. -/
def l4_33_a5_c : List (List ℕ) := [[0, 1, 3], [2, 4, 5]]
def l4_33_a5_p : List (List ℕ) := [[4, 1, 2, 3, 6, 5], [5, 3, 4, 6]]
theorem l4_33_a5_dec : IsPieceDecomp (lGraph 4) l4_33_a5_c l4_33_a5_p :=
  isPieceDecomp_of_checkPieces (by decide +kernel)
theorem l4_33_a5_side : LSide 4 5 (l4_33_a5_p.getD 0 []) (l4_33_a5_p.getD 1 []) ∧
    0 ∉ l4_33_a5_p.getD 0 [] := by decide +kernel

/-- `Q_5 → 3, 4⁺, 6H` with the `4`-path `0, 3, 5, 4, 1` through `y = 5` (V Case 2a, shifted by
`n - 5`). -/
def q5_3_a4_c : List (List ℕ) := [[2, 3, 4]]
def q5_3_a4_p : List (List ℕ) := [[0, 3, 5, 4, 1], [1, 3, 6, 4, 7, 5, 2]]
theorem q5_3_a4_dec : IsPieceDecomp (qGraph 5) q5_3_a4_c q5_3_a4_p :=
  isPieceDecomp_of_checkPieces (by decide +kernel)
theorem q5_3_a4_side : QSide0 5 4 (q5_3_a4_p.getD 0 []) (q5_3_a4_p.getD 1 []) := by decide +kernel

theorem pL4e : HasL0 4 5 (rep 2 0 0) :=
  ⟨_, _, _, l4_33_a5_dec, l4_33_a5_side.1, l4_33_a5_side.2, List.Perm.refl _⟩
theorem pL3e : HasL 3 3 (rep 2 0 0) := hasL_of l3_33_a3_dec l3_33_a3_side l3_33_a3_len rfl
theorem pL2e : HasL 2 1 (rep 2 0 0) := hasL_of l2_33_a1_dec l2_33_a1_side l2_33_a1_len rfl
theorem pQ5e : HasQ0 5 4 (rep 1 0 0) := ⟨_, _, _, q5_3_a4_dec, q5_3_a4_side, List.Perm.refl _⟩

/-! ## The `3^even` chains on `L` -/

/-- `P_6 → 3², 6⁺` added `v` times. -/
theorem chain6 {N K a : ℕ} (hN : 2 ≤ N) (h : HasL N K (rep a 0 0)) :
    ∀ v, HasL (N + 6 * v) (K + 6 * v) (rep (a + 2 * v) 0 0)
  | 0 => h
  | v + 1 => hasL_rep (stepP (x := N + 6 * v) (by omega) (by norm_num) (chain6 hN h v) pP6)
      (by omega) (by omega) (by omega) rfl rfl

/-- The same with `0` kept off the `k`-path. -/
theorem chain6' : ∀ v, HasL0 (4 + 6 * v) (5 + 6 * v) (rep (2 + 2 * v) 0 0)
  | 0 => pL4e
  | v + 1 => by
      have h := (concatP0 (x := 4 + 6 * v) (by omega) (by norm_num) (chain6' v) pP6).perm
        (rep_add _ _ _ 2 0 0)
      rw [show 4 + 6 * v + 6 = 4 + 6 * (v + 1) by ring, show 5 + 6 * v + 6 = 5 + 6 * (v + 1) by ring,
        show 2 + 2 * v + 2 = 2 + 2 * (v + 1) by ring] at h
      exact h

/-- `L_N → 3^a, K⁺, (N-1)H` for `a` even with `1 ≤ ... `: the five residues `N - K ∈ {-1, ..., 3}`
(V's Case 2b bodies). -/
theorem evenL {N K a : ℕ} (hs : 3 * a + K = 2 * N + 3) (ha : a % 2 = 0)
    (hd : (N = K - 1 ∧ 4 ≤ N) ∨ (N = K ∧ 3 ≤ N) ∨ (N = K + 1 ∧ 2 ≤ N) ∨ (N = K + 2 ∧ 7 ≤ N) ∨
      (N = K + 3 ∧ 12 ≤ N)) :
    HasL N K (rep a 0 0) := by
  rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨v, rfl⟩ : ∃ v, N = 4 + 6 * v := ⟨(N - 4) / 6, by omega⟩
    exact hasL_rep (chain6' v).toHasL rfl (by omega) (by omega) rfl rfl
  · obtain ⟨v, rfl⟩ : ∃ v, N = 3 + 6 * v := ⟨(N - 3) / 6, by omega⟩
    exact hasL_rep (chain6 (by norm_num) pL3e v) rfl (by omega) (by omega) rfl rfl
  · obtain ⟨v, rfl⟩ : ∃ v, N = 2 + 6 * v := ⟨(N - 2) / 6, by omega⟩
    exact hasL_rep (chain6 (by norm_num) pL2e v) rfl (by omega) (by omega) rfl rfl
  · obtain ⟨v, rfl⟩ : ∃ v, N = 7 + 6 * v := ⟨(N - 7) / 6, by omega⟩
    exact hasL_rep (stepP (x := 2 + 6 * v) (by omega) (by norm_num) (chain6 (by norm_num) pL2e v)
      pP5') (by omega) (by omega) (by omega) rfl rfl
  · obtain ⟨v, rfl⟩ : ∃ v, N = 12 + 6 * v := ⟨(N - 12) / 6, by omega⟩
    have h7 := stepP (x := 2 + 6 * v) (by omega) (by norm_num) (chain6 (by norm_num) pL2e v) pP5'
    exact hasL_rep (stepP (x := 2 + 6 * v + 5) (by omega) (by norm_num) h7 pP5')
      (by omega) (by omega) (by omega) rfl rfl

/-! ## Case 2: `M = 3^i`, `i` odd -/

/-- **V Lemma 85, Case 2b** (`1 ≤ n - k ≤ 5`), for `n ≥ 16`. -/
theorem case2b {n k i : ℕ} (hn : 16 ≤ n) (hk1 : n ≤ k + 5) (hk2 : k + 1 ≤ n) (hs : 3 * i + k = 2 * n)
    (hi : i % 2 = 1) : HasJH n k (rep i 0 0) :=
  hasJH_rep (stepQ (x := n - 4) (by omega) (by norm_num) (by omega)
    (evenL (N := n - 4) (K := k - 2) (a := i - 1) (by omega) (by omega) (by omega)) pQ4)
    (by omega) (by omega) (by omega) rfl rfl

/-- **V Lemma 85, Case 2a** (`n = k`), for `n ≥ 9`: V's construction. -/
theorem case2a {n i : ℕ} (hn : 9 ≤ n) (hs : 3 * i = n) (hi : i % 2 = 1) : HasJH n n (rep i 0 0) := by
  obtain ⟨v, rfl⟩ : ∃ v, n = 9 + 6 * v := ⟨(n - 9) / 6, by omega⟩
  have h := HasJH.perm (concatQ0 (x := 4 + 6 * v) (by omega) (by norm_num) (by omega) (chain6' v) pQ5e)
    (rep_add _ _ _ 1 0 0)
  exact hasJH_rep h (by omega) (by omega) (by omega) rfl rfl

/-! ## Lemma 85 -/

theorem lemma85_rep {n k a b c : ℕ} (hn : 33 ≤ n) (hk : n ≤ k + 5) (hkn : k ≤ n)
    (hs : 3 * a + 4 * b + 5 * c + k = 2 * n) : HasJH n k (rep a b c) := by
  by_cases h3 : b = 0 ∧ c = 0 ∧ a % 2 = 1
  · obtain ⟨rfl, rfl, ha⟩ := h3
    rcases Nat.lt_or_ge k n with h | h
    · exact case2b (by omega) hk (by omega) (by omega) ha
    · obtain rfl : k = n := by omega
      exact case2a (by omega) (by omega) ha
  · exact route_sound (by unfold Route NE3; omega) hs (by omega) hkn

/-- **V Lemma 85** (for `k ≥ 6`). For `n ≥ 6`, `6 ≤ k`, `n - 5 ≤ k ≤ n` and `M` a list of 3s, 4s and
5s with `ΣM = 2n - k`, there is `J_n → M, k, nH` in which no cycle contains both `i` and `i + n`
(`i ∈ {0, 1, 2}`). -/
theorem lemma85 {n k : ℕ} (hn : 6 ≤ n) (hk : 6 ≤ k) (hj : n ≤ k + 5) (hkn : k ≤ n)
    {M : List ℕ} (hM : Small M) (hs : M.sum + k = 2 * n) : HasJH n k M := by
  rcases Nat.lt_or_ge n 33 with h | h
  · exact lemma84 hn (by omega) hk hj hkn hM hs
  have hc := sum_eq_counts hM
  exact HasJH.perm (lemma85_rep h hj hkn (by omega)) (rep_counts hM).symm

end Alspach.JFW.S123H
