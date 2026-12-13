module

public import Alspach.Sof4KS
public import Alspach.SofPlusData

@[expose] public section

/-!
# SOF, strip `S = {1,2,3,4}`: V Lemmas 55, 56 and 57 (arXiv:1204.3709, §6.1.2, pp. 31-32)

* `lemma55`: `J_n → M, n∗` for `n ≥ 9` (induction with `J⁺1 → 3, 1⁺∗`, `J⁺3 → 4, 5, 3⁺∗`,
  `J⁺4 → 4³, 4⁺∗`, `J⁺5 → 5³, 5⁺∗` and `SofG.stepStar`);
* `lemma56_avoid`: for `9 ≤ k ≤ n`, `J_n → M, k` whose `k`-cycle avoids `{0, 1, 2, 3}` (Case 1:
  concatenation with `J1 → 4`, `J2 → 3, 5`, `J3 → 3⁴`, `J5 → 5⁴`; Case 2: the table on p. 32,
  splicing `J⁺7 → 5⁵, 3⁺`, `J⁺4 → 5³, 1⁺`, `J⁺6 → 5⁴, 4⁺`, `J⁺3 → 5², 2⁺`); `lemma56`: `6 ≤ k ≤ n`;
* `lemma57`: the `(M, k)`-decomposition of `⟨{1,2,3,4}⟩_n` (`SofG.foldCirc`).

The p. 32 table prints `J⁺2 → 5², 2⁺` for the `k = n - 1` row; the graph is `J⁺3` (its first
column is `J_{n-3}`, and `5 + 5 + 2 + 2 = 4·3 + 2`), as in Table 6.
-/

namespace Alspach.JFW.Sof4

open Alspach.JFW Alspach.JFW.SofM Alspach.JFW.SofG
open Alspach.JFW.Sof3 (Small sum_eq_counts HasDecomp)

/-- **V Lemma 55.** For `n ≥ 9` and `M` a list of 3s, 4s and 5s with `ΣM = 3n`,
there is `J_n → M, n∗`. -/
theorem lemma55 (n : ℕ) : 9 ≤ n → ∀ M : List ℕ, Small M → M.sum + n = 4 * n →
    HasStarP .s4 n n M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn M hM hs
  by_cases h13 : n ≤ 13
  · exact lemma54 hn h13 le_rfl hM hs
  have hc := sum_eq_counts hM
  have key : 1 ≤ M.count 3 ∨ (1 ≤ M.count 4 ∧ 1 ≤ M.count 5) ∨ 3 ≤ M.count 4 ∨
      3 ≤ M.count 5 := by omega
  rcases key with h | ⟨h4, h5⟩ | h | h
  · exact stepStar ih q4_1_3_l1s_dec q4_1_3_l1s_side (by decide +kernel) (by omega) le_rfl
      hM (by omega) h (Nat.zero_le _) (Nat.zero_le _)
  · exact stepStar ih q4_3_45_l3s_dec q4_3_45_l3s_side (by decide +kernel) (by omega) (by norm_num)
      hM (by omega) (Nat.zero_le _) h4 h5
  · exact stepStar ih q4_4_444_l4s_dec q4_4_444_l4s_side (by decide +kernel) (by omega) (by norm_num)
      hM (by omega) (Nat.zero_le _) h (Nat.zero_le _)
  · exact stepStar ih q4_5_555_l5s_dec q4_5_555_l5s_side (by decide +kernel) (by omega) (by norm_num)
      hM (by omega) (Nat.zero_le _) (Nat.zero_le _) h

/-- V Lemma 56 for `k ≥ 9`, with the `k`-cycle avoiding `{0, 1, 2, 3}` (the proof's induction
hypothesis). -/
theorem lemma56_avoid (n : ℕ) : ∀ k, 9 ≤ k → k ≤ n → ∀ M : List ℕ, Small M →
    M.sum + k = 4 * n → HasAvoidP .s4 n k M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k hk hkn M hM hs
  by_cases h13 : k ≤ 13
  · exact (lemma54 hk h13 hkn hM hs).avoid hkn
  by_cases hkn' : k = n
  · subst hkn'; exact (lemma55 k hk M hM hs).avoid le_rfl
  have hc := sum_eq_counts hM
  have key : 1 ≤ M.count 4 ∨ (k + 2 ≤ n ∧ 1 ≤ M.count 3 ∧ 1 ≤ M.count 5) ∨
      (k + 3 ≤ n ∧ 4 ≤ M.count 3) ∨ (k + 5 ≤ n ∧ 4 ≤ M.count 5) ∨
      (k + 4 = n ∧ 5 ≤ M.count 5) ∨ (k + 3 = n ∧ 3 ≤ M.count 5) ∨
      (k + 2 = n ∧ 4 ≤ M.count 5) ∨ (k + 1 = n ∧ 2 ≤ M.count 5) := by
    omega
  rcases key with h | ⟨hy, h3, h5⟩ | ⟨hy, h⟩ | ⟨hy, h⟩ | ⟨hy, h⟩ | ⟨hy, h⟩ | ⟨hy, h⟩ | ⟨hy, h⟩
  · exact stepAvoidA ih base_j1 le_rfl hk (by omega) hM (by omega) (Nat.zero_le _) h (Nat.zero_le _)
  · exact stepAvoidA ih base_j2 (by norm_num) hk hy hM (by omega) h3 (Nat.zero_le _) h5
  · exact stepAvoidA ih base_j3 (by norm_num) hk hy hM (by omega) h (Nat.zero_le _) (Nat.zero_le _)
  · exact stepAvoidA ih base_j5 (by norm_num) hk hy hM (by omega) (Nat.zero_le _) (Nat.zero_le _) h
  · exact stepAvoidB lemma55 q4_7_55555_l3_dec q4_7_55555_l3_side (by decide +kernel) (by omega)
      (by omega) hM (by omega) (Nat.zero_le _) (Nat.zero_le _) h
  · exact stepAvoidB lemma55 q4_4_555_l1_dec q4_4_555_l1_side (by decide +kernel) (by omega)
      (by omega) hM (by omega) (Nat.zero_le _) (Nat.zero_le _) h
  · exact stepAvoidB lemma55 q4_6_5555_l4_dec q4_6_5555_l4_side (by decide +kernel) (by omega)
      (by omega) hM (by omega) (Nat.zero_le _) (Nat.zero_le _) h
  · exact stepAvoidB lemma55 q4_3_55_l2_dec q4_3_55_l2_side (by decide +kernel) (by omega)
      (by omega) hM (by omega) (Nat.zero_le _) (Nat.zero_le _) h

/-- **V Lemma 56.** For `6 ≤ k ≤ n` and `M` a list of 3s, 4s and 5s with `ΣM = 4n - k`, there is
`J_n → M, k` whose `k`-cycle contains no pair `i`, `i + n` with `i ∈ {0,1,2,3}`. (The paper's
"furthermore" for the 3-, 4- and 5-cycles is `SofG.sep_short`.) -/
theorem lemma56 {n k : ℕ} (hk : 6 ≤ k) (hkn : k ≤ n) {M : List ℕ} (hM : Small M)
    (hs : M.sum + k = 4 * n) : HasLongP .s4 n k M := by
  by_cases h8 : k ≤ 8
  · exact (lemma53 hk h8 hkn hM hs).long hkn
  · exact (lemma56_avoid n k (by omega) hkn M hM hs).long

/-- **V Lemma 57.** For `S = {1,2,3,4}`, `n ≥ 9`, `3 ≤ k ≤ n` and `M` a list of 3s, 4s and 5s
with `ΣM + k = 4n`, there is an `(M, k)`-decomposition of `⟨S⟩_n`. -/
theorem lemma57 {n : ℕ} [NeZero n] (hn : 9 ≤ n) {k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    {M : List ℕ} (hM : Small M) (hs : M.sum + k = 4 * n) :
    ∃ cs : List (List (ZMod n)), IsDecomp (circulant n {1, 2, 3, 4}) cs ∧
      (cs.map List.length).Perm (k :: M) := by
  have hbase : k ≤ 5 → HasDecomp .s4 n (k :: M) := by
    intro h5
    refine lemma52 n (k :: M) ?_ (by rw [List.sum_cons]; omega)
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · omega
    · exact hM m hm
  have h := foldCirc (P := .s4) hn hM hbase (fun h6 => lemma56 h6 hkn hM hs)
  rwa [differences_s4] at h

end Alspach.JFW.Sof4
