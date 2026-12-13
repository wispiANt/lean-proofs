module

public import Alspach.Sof5KS

@[expose] public section

/-!
# SOF, strip `S = {1,2,3,4,6}`: V Lemmas 61, 62 and 63 (arXiv:1204.3709, §6.1.3, pp. 35-36)

* `lemma61`: `J_n → M, n∗` for `n ≥ 11` (induction with `J⁺4 → 4⁴, 4⁺∗`, `J⁺5 → 5⁴, 5⁺∗`,
  `J⁺6 → 3⁸, 6⁺∗` and `SofG.stepStar`);
* `lemma62_avoid`: for `17 ≤ k ≤ n`, `J_n → M, k` whose `k`-cycle avoids `{0, …, 5}` (Case 1:
  concatenation with `J1 → 5`, `J3 → 3, 4³`, `J4 → 4⁵`, `J6 → 3¹⁰`; Case 2: the table on p. 36,
  splicing `J_{n-y} → M - Y, (n-y)∗` with `J⁺_y → Y, l⁺`); `lemma62`: `6 ≤ k ≤ n`, `n ≥ 13`;
* `lemma63`: the `(M, k)`-decomposition of `⟨{1,2,3,4,6}⟩_n`, with V's two exceptions.

**Gap in V, repaired.** V's Case 2 takes `n = 18`, `k = 17`, `M = 3²³, 4` from the Table 9 entry
`J18 → 3²³, 4, 17`, but that 17-cycle `(0,6,3,5,1,7,10,13,16,22,19,21,17,14,8,2,4)` holds `4` and
`22 = 4 + 18` (also `1, 19` and `3, 21`), so it does not fold onto `⟨S⟩_18`: Lemma 62's
"furthermore" fails there. A computer search found `J⁺6 → 3⁷, 4, 5⁺` (below); spliced after
`J12 → 3¹⁶, 12∗` (Lemma 61) it gives the case with the 17-cycle on `{6, …, 23}`.
-/

namespace Alspach.JFW.Sof5

open Alspach.JFW Alspach.JFW.SofM Alspach.JFW.SofG Alspach.JFW.SofGlue
open Alspach.JFW.Sof3 (Small sum_eq_counts length_eq_counts HasDecomp)

/-- Added (computer search): `J⁺6 → 3⁷, 4, 5⁺`; paths `0-3`, `1-4` and `2,6,9,7,8,11,5`. -/
def q5_6_33333334_l5 : List (List ℕ) :=
  [[0, 4, 6], [1, 5, 7], [2, 3, 4], [2, 5, 8], [3, 5, 9], [3, 6, 7], [4, 5, 6, 8], [4, 7, 10]]
def q5_6_33333334_l5_q : List ((ℕ × ℕ) × List ℕ) :=
  [((0, 3), []), ((1, 4), []), ((2, 5), [6, 9, 7, 8, 11])]
theorem q5_6_33333334_l5_dec : IsPlusDecompM .s5 6 q5_6_33333334_l5 q5_6_33333334_l5_q :=
  isPlusDecompM_of_check (by decide +kernel)
theorem q5_6_33333334_l5_side : PlusLenM 5 q5_6_33333334_l5_q := by decide +kernel

/-- **V Lemma 61.** For `n ≥ 11` and `M` a list of 3s, 4s and 5s with `ΣM = 4n`,
there is `J_n → M, n∗`. -/
theorem lemma61 (n : ℕ) : 11 ≤ n → ∀ M : List ℕ, Small M → M.sum + n = 5 * n →
    HasStarP .s5 n n M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn M hM hs
  by_cases h16 : n ≤ 16
  · exact lemma60 hn h16 le_rfl hM hs
  have hc := sum_eq_counts hM
  have key : 4 ≤ M.count 4 ∨ 4 ≤ M.count 5 ∨ 8 ≤ M.count 3 := by omega
  rcases key with h | h | h
  · exact stepStar (a := 0) (b := 4) (c := 0) ih q5_4_4444_l4s_dec q5_4_4444_l4s_side
      (by decide +kernel) (by omega) (by norm_num) hM (by omega) (by omega) h (by omega)
  · exact stepStar (a := 0) (b := 0) (c := 4) ih q5_5_5555_l5s_dec q5_5_5555_l5s_side
      (by decide +kernel) (by omega) (by norm_num) hM (by omega) (by omega) (by omega) h
  · exact stepStar (a := 8) (b := 0) (c := 0) ih q5_6_33333333_l6s_dec q5_6_33333333_l6s_side
      (by decide +kernel) (by omega) (by norm_num) hM (by omega) h (by omega) (by omega)

/-- V Lemma 62 for `k ≥ 17`, with the `k`-cycle avoiding `{0, …, 5}` (the proof's induction
hypothesis). -/
theorem lemma62_avoid (n : ℕ) : ∀ k, 17 ≤ k → k ≤ n → ∀ M : List ℕ, Small M →
    M.sum + k = 5 * n → HasAvoidP .s5 n k M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k hk hkn M hM hs
  by_cases hkn' : k = n
  · subst hkn'; exact (lemma61 k (by omega) M hM hs).avoid le_rfl
  have hc := sum_eq_counts hM
  -- Case 1 and the concatenations of Case 2
  by_cases h5 : 1 ≤ M.count 5
  · exact stepAvoidA (a := 0) (b := 0) (c := 1) ih base_j1_5 le_rfl hk (by omega) hM (by omega)
      (by omega) (by omega) h5
  by_cases h3 : k + 3 ≤ n ∧ 1 ≤ M.count 3 ∧ 3 ≤ M.count 4
  · exact stepAvoidA (a := 1) (b := 3) (c := 0) ih base_j3_3444 (by norm_num) hk (by omega) hM
      (by omega) (by omega) (by omega) (by omega)
  by_cases h4 : k + 4 ≤ n ∧ 5 ≤ M.count 4
  · exact stepAvoidA (a := 0) (b := 5) (c := 0) ih base_j4_44444 (by norm_num) hk (by omega) hM
      (by omega) (by omega) (by omega) (by omega)
  by_cases h6 : k + 6 ≤ n
  · have h10 : 10 ≤ M.count 3 := by omega
    exact stepAvoidA (a := 10) (b := 0) (c := 0) ih base_j6_3333333333 (by norm_num) hk h6 hM
      (by omega) h10 (by omega) (by omega)
  -- Case 2, the table on p. 36: `J_{n-y} → M - Y, (n-y)∗` spliced with `J⁺_y → Y, l⁺`
  have hd : k + 5 = n ∨ k + 4 = n ∨ k + 3 = n ∨ k + 2 = n ∨ k + 1 = n := by omega
  rcases hd with hd | hd | hd | hd | hd
  · -- k = n - 5: J⁺10 → 3¹⁵, 5⁺
    exact stepAvoidB (a := 15) (b := 0) (c := 0) lemma61 q5_10_333333333333333_l5_dec
      q5_10_333333333333333_l5_side (by decide +kernel) (by omega) (by omega) hM (by omega)
      (by omega) (by omega) (by omega)
  · -- k = n - 4: J⁺11 → 3¹⁶, 7⁺; n = 21: J⁺9 → 3¹², 4, 5⁺ (V's J21 → 3²⁸, 4, 17)
    have key : (22 ≤ n ∧ 16 ≤ M.count 3) ∨ (12 ≤ M.count 3 ∧ 1 ≤ M.count 4) := by omega
    rcases key with h | h
    · exact stepAvoidB (a := 16) (b := 0) (c := 0) lemma61 q5_11_3333333333333333_l7_dec
        q5_11_3333333333333333_l7_side (by decide +kernel) (by omega) (by omega) hM (by omega)
        (by omega) (by omega) (by omega)
    · exact stepAvoidB (a := 12) (b := 1) (c := 0) lemma61 q5_9_3333333333334_l5_dec
        q5_9_3333333333334_l5_side (by decide +kernel) (by omega) (by omega) hM (by omega)
        (by omega) (by omega) (by omega)
  · -- k = n - 3: J⁺9 → 3¹³, 6⁺
    exact stepAvoidB (a := 13) (b := 0) (c := 0) lemma61 q5_9_3333333333333_l6_dec
      q5_9_3333333333333_l6_side (by decide +kernel) (by omega) (by omega) hM (by omega)
      (by omega) (by omega) (by omega)
  · -- k = n - 2: J⁺7 → 3¹⁰, 5⁺ or J⁺5 → 3², 4⁴, 3⁺
    have key : 10 ≤ M.count 3 ∨ (2 ≤ M.count 3 ∧ 4 ≤ M.count 4) := by omega
    rcases key with h | h
    · exact stepAvoidB (a := 10) (b := 0) (c := 0) lemma61 q5_7_3333333333_l5_dec
        q5_7_3333333333_l5_side (by decide +kernel) (by omega) (by omega) hM (by omega)
        (by omega) (by omega) (by omega)
    · exact stepAvoidB (a := 2) (b := 4) (c := 0) lemma61 q5_5_334444_l3_dec
        q5_5_334444_l3_side (by decide +kernel) (by omega) (by omega) hM (by omega)
        (by omega) (by omega) (by omega)
  · -- k = n - 1: J⁺8 → 3¹¹, 7⁺, J⁺4 → 3³, 4², 3⁺, or (added) J⁺6 → 3⁷, 4, 5⁺
    have key : (19 ≤ n ∧ 11 ≤ M.count 3) ∨ (3 ≤ M.count 3 ∧ 2 ≤ M.count 4) ∨
        (7 ≤ M.count 3 ∧ 1 ≤ M.count 4) := by omega
    rcases key with h | h | h
    · exact stepAvoidB (a := 11) (b := 0) (c := 0) lemma61 q5_8_33333333333_l7_dec
        q5_8_33333333333_l7_side (by decide +kernel) (by omega) (by omega) hM (by omega)
        (by omega) (by omega) (by omega)
    · exact stepAvoidB (a := 3) (b := 2) (c := 0) lemma61 q5_4_33344_l3_dec
        q5_4_33344_l3_side (by decide +kernel) (by omega) (by omega) hM (by omega)
        (by omega) (by omega) (by omega)
    · exact stepAvoidB (a := 7) (b := 1) (c := 0) lemma61 q5_6_33333334_l5_dec
        q5_6_33333334_l5_side (by decide +kernel) (by omega) (by omega) hM (by omega)
        (by omega) (by omega) (by omega)

/-- **V Lemma 62.** For `6 ≤ k ≤ n`, `n ≥ 13` and `M` a list of 3s, 4s and 5s with `ΣM = 5n - k`,
there is `J_n → M, k` whose `k`-cycle contains no pair `i`, `i + n` with `i ∈ {0, …, 5}`. (The
"furthermore" for the 3-, 4- and 5-cycles is `SofG.sep_short`.) -/
theorem lemma62 {n k : ℕ} (hk : 6 ≤ k) (hkn : k ≤ n) (hn : 13 ≤ n) {M : List ℕ} (hM : Small M)
    (hs : M.sum + k = 5 * n) : HasLongP .s5 n k M := by
  by_cases h10 : k ≤ 10
  · exact (lemma59 hk h10 hkn hM hs).long (by omega)
  by_cases h16 : k ≤ 16
  · exact ((lemma60 (by omega) h16 hkn hM hs).avoid hkn).long
  · exact (lemma62_avoid n k (by omega) hkn M hM hs).long

/-- **V Lemma 63.** For `S = {1,2,3,4,6}`, `n ≥ 13`, `3 ≤ k ≤ n` and `M` a list of 3s, 4s and 5s
with `ΣM + k = 5n`, there is an `(M, k)`-decomposition of `⟨S⟩_n`, except possibly when
`n ≡ 3 (mod 6)` and `(M, k) = (3^{5n/3})`, or `n ≡ 4 (mod 6)` and `(M, k) = (3^{(5n-5)/3}, 5)`. -/
theorem lemma63 {n : ℕ} [NeZero n] (hn : 13 ≤ n) {k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    {M : List ℕ} (hM : Small M) (hs : M.sum + k = 5 * n)
    (hV : ¬ ((n % 6 = 3 ∧ (k :: M).count 3 = (k :: M).length) ∨
      (n % 6 = 4 ∧ (k :: M).count 5 = 1 ∧ (k :: M).count 3 + 1 = (k :: M).length))) :
    ∃ cs : List (List (ZMod n)), IsDecomp (circulant n {1, 2, 3, 4, 6}) cs ∧
      (cs.map List.length).Perm (k :: M) := by
  have hbase : k ≤ 5 → HasDecomp .s5 n (k :: M) := by
    intro h5
    have hK : Small (k :: M) := by
      intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · omega
      · exact hM m hm
    have hc := sum_eq_counts hK
    have hl := length_eq_counts hK
    have hsum : (k :: M).sum = 5 * n := by rw [List.sum_cons]; omega
    refine lemma58 n (k :: M) hK hsum ?_
    unfold Ex5
    omega
  have h := foldCirc (P := .s5) hn hM hbase (fun h6 => lemma62 h6 hkn hn hM hs)
  rwa [differences_s5] at h

end Alspach.JFW.Sof5
