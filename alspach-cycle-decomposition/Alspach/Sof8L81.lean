module

public import Alspach.Sof8KS
public import Alspach.SofPlusData

@[expose] public section

/-!
# SOF, strip `S = {1,...,8}`: V Lemmas 79, 80 and 81 (arXiv:1204.3709, §6.1.6, pp. 45-47)

* `lemma79`: `J_n → M, n∗` for `n ≥ 9` (Lemma 78 for `n ≤ 14`, then induction with `J⁺4 → 4⁷, 4⁺∗`,
  `J⁺5 → 5⁷, 5⁺∗`, `J⁺6 → 3¹⁴, 6⁺∗`, `SofG.stepStar`);
* `lemma80_avoid`: for `9 ≤ k ≤ n`, `J_n → M, k` whose `k`-cycle avoids `{0, …, 8}` (Lemma 78,
  Lemma 79, then Case 1: concatenation with `J1 → 4²`, `J1 → 3, 5`, `J5 → 5⁸`, `J6 → 3¹⁶`; Case 2:
  the p. 46 table via `SofG.stepAvoidB`); `lemma80`: `6 ≤ k ≤ n`, `n ≥ 9` (`k ≤ 8` by Lemma 77);
* `lemma81`: the `(M, k)`-decomposition of `⟨{1,…,8}⟩_n`, `n ≥ 17` (`SofG.foldCirc`).

The p. 46 table row `k = n - 5` prints `J⁺7 → 3¹⁴, 2⁺`; its first column (`M - (3¹⁸)`) and the edge
count (`J⁺7`: 60 edges = 54 + 2 + 4) say `3¹⁸`, which is the entry used. Every row's `k = n - y + l`
was checked against its edge count. Case 2 with no 3s at `k = n - 5` uses `J5 → 5⁸` (`k + 5 ≤ n`).
-/

namespace Alspach.JFW.Sof8

open Alspach.JFW Alspach.JFW.SofM Alspach.JFW.SofG Alspach.JFW.SofGlue
open Alspach.JFW.Sof3 (Small sum_eq_counts rep HasDecomp hasDecomp_of)

theorem base_j1a : HasDecomp .s8 1 (rep 0 2 0) := hasDecomp_of j1_44_dec j1_44_len (by decide)
theorem base_j1b : HasDecomp .s8 1 (rep 1 0 1) := hasDecomp_of j1_35_dec j1_35_len (by decide)
theorem base_j5 : HasDecomp .s8 5 (rep 0 0 8) := hasDecomp_of j5_55555555_dec j5_55555555_len (by decide)
theorem base_j6 : HasDecomp .s8 6 (rep 16 0 0) :=
  hasDecomp_of j6_3333333333333333_dec j6_3333333333333333_len (by decide)

/-- **V Lemma 79.** For `n ≥ 9` and `M` a list of 3s, 4s and 5s with `ΣM = 7n`,
there is `J_n → M, n∗`. -/
theorem lemma79 (n : ℕ) : 9 ≤ n → ∀ M : List ℕ, Small M → M.sum + n = 8 * n →
    HasStarP .s8 n n M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn M hM hs
  by_cases h14 : n ≤ 14
  · exact lemma78 hn h14 le_rfl hM hs
  have hc := sum_eq_counts hM
  have key : 7 ≤ M.count 4 ∨ 7 ≤ M.count 5 ∨ 14 ≤ M.count 3 := by omega
  rcases key with h | h | h
  · exact stepStar ih q8_4_4444444_l4s_dec q8_4_4444444_l4s_side (by decide +kernel) (by omega)
      (by norm_num) hM (by omega) (Nat.zero_le _) h (Nat.zero_le _)
  · exact stepStar ih q8_5_5555555_l5s_dec q8_5_5555555_l5s_side (by decide +kernel) (by omega)
      (by norm_num) hM (by omega) (Nat.zero_le _) (Nat.zero_le _) h
  · exact stepStar ih q8_6_33333333333333_l6s_dec q8_6_33333333333333_l6s_side (by decide +kernel)
      (by omega) (by norm_num) hM (by omega) h (Nat.zero_le _) (Nat.zero_le _)

/-- V Lemma 80 for `k ≥ 9`, with the `k`-cycle avoiding `{0, …, 8}` (the proof's induction
hypothesis). -/
theorem lemma80_avoid (n : ℕ) : ∀ k, 9 ≤ k → k ≤ n → ∀ M : List ℕ, Small M →
    M.sum + k = 8 * n → HasAvoidP .s8 n k M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k hk hkn M hM hs
  by_cases h14 : k ≤ 14
  · exact (lemma78 hk h14 hkn hM hs).avoid hkn
  by_cases hkn' : k = n
  · subst hkn'; exact (lemma79 k hk M hM hs).avoid le_rfl
  have hc := sum_eq_counts hM
  -- `J1 → 4²` and `J1 → 3, 5` (k + 1 ≤ n always): then at most one 4, and no 3 or no 5
  rcases Nat.lt_or_ge (M.count 4) 2 with h4 | h4
  swap
  · exact stepAvoidA ih base_j1a le_rfl hk (by omega) hM (by omega) (Nat.zero_le _) h4 (Nat.zero_le _)
  by_cases h35 : 1 ≤ M.count 3 ∧ 1 ≤ M.count 5
  · exact stepAvoidA ih base_j1b le_rfl hk (by omega) hM (by omega) h35.1 (Nat.zero_le _) h35.2
  have h0 : M.count 3 = 0 ∨ M.count 5 = 0 := by omega
  rcases (show k + 6 ≤ n ∨ k + 5 = n ∨ k + 4 = n ∨ k + 3 = n ∨ k + 2 = n ∨ k + 1 = n by omega)
    with hy | hy | hy | hy | hy | hy
  · -- Case 1 (k + 6 ≤ n)
    rcases h0 with h0 | h0
    · exact stepAvoidA ih base_j5 (by norm_num) hk (by omega) hM (by omega) (Nat.zero_le _)
        (Nat.zero_le _) (by omega)
    · exact stepAvoidA ih base_j6 (by norm_num) hk (by omega) hM (by omega) (by omega)
        (Nat.zero_le _) (Nat.zero_le _)
  · -- Case 2, k = n - 5
    rcases h0 with h0 | h0
    · exact stepAvoidA ih base_j5 (by norm_num) hk (by omega) hM (by omega) (Nat.zero_le _)
        (Nat.zero_le _) (by omega)
    · exact stepAvoidB (a := 18) (b := 0) (c := 0) lemma79 q8_7_333333333333333333_l2_dec
        q8_7_333333333333333333_l2_side (by decide +kernel) (by omega) (by omega) hM (by omega)
        (by omega) (by omega) (by omega)
  · -- Case 2, k = n - 4
    rcases h0 with h0 | h0
    · exact stepAvoidB (a := 0) (b := 0) (c := 12) lemma79 q8_8_555555555555_l4_dec
        q8_8_555555555555_l4_side (by decide +kernel) (by omega) (by omega) hM (by omega)
        (by omega) (by omega) (by omega)
    · exact stepAvoidB (a := 13) (b := 0) (c := 0) lemma79 q8_5_3333333333333_l1_dec
        q8_5_3333333333333_l1_side (by decide +kernel) (by omega) (by omega) hM (by omega)
        (by omega) (by omega) (by omega)
  · -- Case 2, k = n - 3
    rcases h0 with h0 | h0
    · exact stepAvoidB (a := 0) (b := 0) (c := 9) lemma79 q8_6_555555555_l3_dec
        q8_6_555555555_l3_side (by decide +kernel) (by omega) (by omega) hM (by omega)
        (by omega) (by omega) (by omega)
    · exact stepAvoidB (a := 15) (b := 0) (c := 0) lemma79 q8_6_333333333333333_l3_dec
        q8_6_333333333333333_l3_side (by decide +kernel) (by omega) (by omega) hM (by omega)
        (by omega) (by omega) (by omega)
  · -- Case 2, k = n - 2
    rcases h0 with h0 | h0
    · exact stepAvoidB (a := 0) (b := 0) (c := 6) lemma79 q8_4_555555_l2_dec
        q8_4_555555_l2_side (by decide +kernel) (by omega) (by omega) hM (by omega)
        (by omega) (by omega) (by omega)
    · exact stepAvoidB (a := 10) (b := 0) (c := 0) lemma79 q8_4_3333333333_l2_dec
        q8_4_3333333333_l2_side (by decide +kernel) (by omega) (by omega) hM (by omega)
        (by omega) (by omega) (by omega)
  · -- Case 2, k = n - 1
    rcases h0 with h0 | h0
    · exact stepAvoidB (a := 0) (b := 0) (c := 3) lemma79 q8_2_555_l1_dec
        q8_2_555_l1_side (by decide +kernel) (by omega) (by omega) hM (by omega)
        (by omega) (by omega) (by omega)
    · exact stepAvoidB (a := 5) (b := 0) (c := 0) lemma79 q8_2_33333_l1_dec
        q8_2_33333_l1_side (by decide +kernel) (by omega) (by omega) hM (by omega)
        (by omega) (by omega) (by omega)

/-- **V Lemma 80.** For `6 ≤ k ≤ n`, `n ≥ 9` and `M` a list of 3s, 4s and 5s with `ΣM = 8n - k`,
there is `J_n → M, k` whose `k`-cycle contains no pair `i`, `i + n` with `i ∈ {0, …, 8}`. (The
paper's "furthermore" for the 3-, 4- and 5-cycles is `SofG.sep_short`.) -/
theorem lemma80 {n k : ℕ} (hn : 9 ≤ n) (hk : 6 ≤ k) (hkn : k ≤ n) {M : List ℕ} (hM : Small M)
    (hs : M.sum + k = 8 * n) : HasLongP .s8 n k M := by
  by_cases h8 : k ≤ 8
  · exact ((lemma77 hk h8 hn hM hs).avoid hn).long
  · exact (lemma80_avoid n k (by omega) hkn M hM hs).long

/-- **V Lemma 81.** For `S = {1,…,8}`, `n ≥ 17`, `3 ≤ k ≤ n` and `M` a list of 3s, 4s and 5s
with `ΣM + k = 8n`, there is an `(M, k)`-decomposition of `⟨S⟩_n`. -/
theorem lemma81 {n : ℕ} [NeZero n] (hn : 17 ≤ n) {k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    {M : List ℕ} (hM : Small M) (hs : M.sum + k = 8 * n) :
    ∃ cs : List (List (ZMod n)), IsDecomp (circulant n {1, 2, 3, 4, 5, 6, 7, 8}) cs ∧
      (cs.map List.length).Perm (k :: M) := by
  have hbase : k ≤ 5 → HasDecomp .s8 n (k :: M) := by
    intro h5
    have hkM : Small (k :: M) := by
      intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · omega
      · exact hM m hm
    have hc := sum_eq_counts hkM
    refine lemma76 n (k :: M) hkM (by rw [List.sum_cons]; omega) ?_
    intro hE
    unfold Ex8 at hE
    rw [List.sum_cons] at hc
    omega
  have h := foldCirc (P := .s8) hn hM hbase (fun h6 => lemma80 (by omega) h6 hkn hM hs)
  rwa [differences_s8] at h

end Alspach.JFW.Sof8
