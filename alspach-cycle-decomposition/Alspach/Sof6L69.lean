module

public import Alspach.Sof6KS
public import Alspach.SofPlusData

@[expose] public section

/-!
# SOF, strip `S = {1,2,3,4,5,7}`: V Lemmas 67, 68 and 69 (arXiv:1204.3709, §6.1.4, pp. 38-39)

* `lemma67`: `J_n → M, n∗` for `n ≥ 7` (induction with `J⁺4 → 5⁴, 4⁺∗`, `J⁺4 → 4⁵, 4⁺∗` (the
  Table 12 repair) and `J⁺6 → 3¹⁰, 6⁺∗`, `SofG.stepStar`);
* `lemma68_avoid`: for `7 ≤ k ≤ n`, `J_n → M, k` whose `k`-cycle avoids `{0, …, 6}` (Case 1:
  concatenation with `J1 → 3²`, `J2 → 3,4,5`, `J3 → 4²,5²`, `J4 → 4⁶`, `J4 → 4,5⁴`, `J5 → 5⁶`;
  Case 2: the p. 39 table via `SofG.stepAvoidB`); `lemma68`: `6 ≤ k ≤ n`, `n ≥ 10`;
* `lemma69`: the `(M, k)`-decomposition of `⟨{1,2,3,4,5,7}⟩_n`, `n ≥ 15` (`SofG.foldCirc`).

Gap in V, repaired: the p. 39 table's row `k = n - 1`, `ν₃ = 0` lists `J⁺3 → 4³, 5, 1⁺`, which gives
`k = n - 2` (`J⁺3` has 19 edges: 17 in cycles, 2 in the path). Lists with no 3 and exactly four 4s
(e.g. `n = 14`, `k = 13`, `M = 4⁴, 5¹¹`) are then not covered. `q6_4_44445_l3` below,
`J⁺4 → 4⁴, 5, 3⁺` (found by computer search), closes it.
-/

namespace Alspach.JFW.Sof6

open Alspach.JFW Alspach.JFW.SofM Alspach.JFW.SofG Alspach.JFW.SofGlue
open Alspach.JFW.Sof3 (Small sum_eq_counts rep HasDecomp hasDecomp_of)

/-- Added (computer search): `J⁺4 → 4⁴, 5, 3⁺`, the path `4, 8, 7, 9, 6`. -/
def q6_4_44445_l3 : List (List ℕ) :=
  [[0, 5, 8, 6, 7], [1, 6, 10, 8], [2, 7, 5, 9], [3, 6, 4, 7], [3, 8, 9, 10]]
def q6_4_44445_l3_q : List ((ℕ × ℕ) × List ℕ) := [((4, 6), [8, 7, 9])]
theorem q6_4_44445_l3_dec : IsPlusDecompM .s6 4 q6_4_44445_l3 q6_4_44445_l3_q :=
  isPlusDecompM_of_check (by decide +kernel)
theorem q6_4_44445_l3_side : PlusLenM 3 q6_4_44445_l3_q := by decide +kernel

theorem base_j1 : HasDecomp .s6 1 (rep 2 0 0) := hasDecomp_of j1_33_dec j1_33_len (by decide)
theorem base_j2 : HasDecomp .s6 2 (rep 1 1 1) := hasDecomp_of j2_345_dec j2_345_len (by decide)
theorem base_j3 : HasDecomp .s6 3 (rep 0 2 2) := hasDecomp_of j3_4455_dec j3_4455_len (by decide)
theorem base_j4a : HasDecomp .s6 4 (rep 0 6 0) := hasDecomp_of j4_444444_dec j4_444444_len (by decide)
theorem base_j4b : HasDecomp .s6 4 (rep 0 1 4) := hasDecomp_of j4_45555_dec j4_45555_len (by decide)
theorem base_j5 : HasDecomp .s6 5 (rep 0 0 6) := hasDecomp_of j5_555555_dec j5_555555_len (by decide)

/-- **V Lemma 67.** For `n ≥ 7` and `M` a list of 3s, 4s and 5s with `ΣM = 5n`,
there is `J_n → M, n∗`. -/
theorem lemma67 (n : ℕ) : 7 ≤ n → ∀ M : List ℕ, Small M → M.sum + n = 6 * n →
    HasStarP .s6 n n M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn M hM hs
  by_cases h12 : n ≤ 12
  · exact lemma66 hn h12 le_rfl hM hs
  have hc := sum_eq_counts hM
  have key : 4 ≤ M.count 5 ∨ 5 ≤ M.count 4 ∨ 10 ≤ M.count 3 := by omega
  rcases key with h | h | h
  · exact stepStar ih q6_4_5555_l4s_dec q6_4_5555_l4s_side (by decide +kernel) (by omega)
      (by norm_num) hM (by omega) (Nat.zero_le _) (Nat.zero_le _) h
  · exact stepStar ih q6_4_44444_l4s_dec q6_4_44444_l4s_side (by decide +kernel) (by omega)
      (by norm_num) hM (by omega) (Nat.zero_le _) h (Nat.zero_le _)
  · exact stepStar ih q6_6_3333333333_l6s_dec q6_6_3333333333_l6s_side (by decide +kernel)
      (by omega) (by norm_num) hM (by omega) h (Nat.zero_le _) (Nat.zero_le _)

/-- V Lemma 68 for `k ≥ 7`, with the `k`-cycle avoiding `{0, …, 6}` (the proof's induction
hypothesis). -/
theorem lemma68_avoid (n : ℕ) : ∀ k, 7 ≤ k → k ≤ n → ∀ M : List ℕ, Small M →
    M.sum + k = 6 * n → HasAvoidP .s6 n k M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k hk hkn M hM hs
  by_cases h12 : k ≤ 12
  · exact (lemma66 hk h12 hkn hM hs).avoid hkn
  by_cases hkn' : k = n
  · subst hkn'; exact (lemma67 k hk M hM hs).avoid le_rfl
  have hc := sum_eq_counts hM
  rcases Nat.lt_or_ge (M.count 3) 2 with h3 | h3
  swap
  · exact stepAvoidA ih base_j1 le_rfl hk (by omega) hM (by omega) h3 (Nat.zero_le _) (Nat.zero_le _)
  -- at most one 3: by `n - k`; Case 2 uses the p. 39 table (`J_{n-y} → X, (n-y)∗` spliced with `J⁺_y → Y, l⁺`)
  rcases (show k + 5 ≤ n ∨ k + 4 = n ∨ k + 3 = n ∨ k + 2 = n ∨ k + 1 = n by omega) with hy | hy | hy | hy | hy
  · -- Case 1 (k + 5 ≤ n)
    have key : (1 ≤ M.count 3 ∧ 1 ≤ M.count 4 ∧ 1 ≤ M.count 5) ∨
        (2 ≤ M.count 4 ∧ 2 ≤ M.count 5) ∨
        (6 ≤ M.count 4) ∨
        (1 ≤ M.count 4 ∧ 4 ≤ M.count 5) ∨
        (6 ≤ M.count 5) := by
        obtain ⟨c, hc3⟩ : ∃ c, M.count 3 = c := ⟨_, rfl⟩
        have hcT : c < 2 := hc3 ▸ h3
        interval_cases c <;> omega
    rcases key with h | h | h | h | h
    · exact stepAvoidA ih base_j2 (by norm_num) hk (by omega) hM (by omega) (by omega) (by omega) (by omega)
    · exact stepAvoidA ih base_j3 (by norm_num) hk (by omega) hM (by omega) (by omega) (by omega) (by omega)
    · exact stepAvoidA ih base_j4a (by norm_num) hk (by omega) hM (by omega) (by omega) (by omega) (by omega)
    · exact stepAvoidA ih base_j4b (by norm_num) hk (by omega) hM (by omega) (by omega) (by omega) (by omega)
    · exact stepAvoidA ih base_j5 (by norm_num) hk (by omega) hM (by omega) (by omega) (by omega) (by omega)
  · -- Case 2, k = n - 4: concatenation (k + 4 = n)
    have key : (1 ≤ M.count 3 ∧ 1 ≤ M.count 4 ∧ 1 ≤ M.count 5) ∨
        (2 ≤ M.count 4 ∧ 2 ≤ M.count 5) ∨
        (6 ≤ M.count 4) ∨
        (1 ≤ M.count 4 ∧ 4 ≤ M.count 5) := by
        obtain ⟨c, hc3⟩ : ∃ c, M.count 3 = c := ⟨_, rfl⟩
        have hcT : c < 2 := hc3 ▸ h3
        interval_cases c <;> omega
    rcases key with h | h | h | h
    · exact stepAvoidA ih base_j2 (by norm_num) hk (by omega) hM (by omega) (by omega) (by omega) (by omega)
    · exact stepAvoidA ih base_j3 (by norm_num) hk (by omega) hM (by omega) (by omega) (by omega) (by omega)
    · exact stepAvoidA ih base_j4a (by norm_num) hk (by omega) hM (by omega) (by omega) (by omega) (by omega)
    · exact stepAvoidA ih base_j4b (by norm_num) hk (by omega) hM (by omega) (by omega) (by omega) (by omega)
  · -- Case 2, k = n - 3 (k + 3 = n)
    have key : (1 ≤ M.count 3 ∧ 1 ≤ M.count 4 ∧ 1 ≤ M.count 5) ∨
        (2 ≤ M.count 4 ∧ 2 ≤ M.count 5) ∨
        (1 ≤ M.count 3 ∧ 5 ≤ M.count 4) ∨
        (1 ≤ M.count 3 ∧ 4 ≤ M.count 5) ∨
        (7 ≤ M.count 4) := by
        obtain ⟨c, hc3⟩ : ∃ c, M.count 3 = c := ⟨_, rfl⟩
        have hcT : c < 2 := hc3 ▸ h3
        interval_cases c <;> omega
    rcases key with h | h | h | h | h
    · exact stepAvoidA ih base_j2 (by norm_num) hk (by omega) hM (by omega) (by omega) (by omega) (by omega)
    · exact stepAvoidA ih base_j3 (by norm_num) hk (by omega) hM (by omega) (by omega) (by omega) (by omega)
    · exact stepAvoidB (a := 1) (b := 5) (c := 0) lemma67 q6_4_344444_l1_dec q6_4_344444_l1_side (by decide +kernel) (by omega)
        (by omega) hM (by omega) (by omega) (by omega) (by omega)
    · exact stepAvoidB (a := 1) (b := 0) (c := 4) lemma67 q6_4_35555_l1_dec q6_4_35555_l1_side (by decide +kernel) (by omega)
        (by omega) hM (by omega) (by omega) (by omega) (by omega)
    · exact stepAvoidB (a := 0) (b := 7) (c := 0) lemma67 q6_5_4444444_l2_dec q6_5_4444444_l2_side (by decide +kernel) (by omega)
        (by omega) hM (by omega) (by omega) (by omega) (by omega)
  · -- Case 2, k = n - 2 (k + 2 = n)
    have key : (1 ≤ M.count 3 ∧ 1 ≤ M.count 4 ∧ 1 ≤ M.count 5) ∨
        (1 ≤ M.count 3 ∧ 6 ≤ M.count 4) ∨
        (3 ≤ M.count 4 ∧ 1 ≤ M.count 5) ∨
        (8 ≤ M.count 4) := by
        obtain ⟨c, hc3⟩ : ∃ c, M.count 3 = c := ⟨_, rfl⟩
        have hcT : c < 2 := hc3 ▸ h3
        interval_cases c <;> omega
    rcases key with h | h | h | h
    · exact stepAvoidA ih base_j2 (by norm_num) hk (by omega) hM (by omega) (by omega) (by omega) (by omega)
    · exact stepAvoidB (a := 1) (b := 6) (c := 0) lemma67 q6_5_3444444_l3_dec q6_5_3444444_l3_side (by decide +kernel) (by omega)
        (by omega) hM (by omega) (by omega) (by omega) (by omega)
    · exact stepAvoidB (a := 0) (b := 3) (c := 1) lemma67 q6_3_4445_l1_dec q6_3_4445_l1_side (by decide +kernel) (by omega)
        (by omega) hM (by omega) (by omega) (by omega) (by omega)
    · exact stepAvoidB (a := 0) (b := 8) (c := 0) lemma67 q6_6_44444444_l4_dec q6_6_44444444_l4_side (by decide +kernel) (by omega)
        (by omega) hM (by omega) (by omega) (by omega) (by omega)
  · -- Case 2, k = n - 1 (B15: the added J⁺4 → 4⁴, 5, 3⁺) (k + 1 = n)
    have key : (1 ≤ M.count 3 ∧ 2 ≤ M.count 4) ∨
        (9 ≤ M.count 4) ∨
        (4 ≤ M.count 4 ∧ 1 ≤ M.count 5) := by
        obtain ⟨c, hc3⟩ : ∃ c, M.count 3 = c := ⟨_, rfl⟩
        have hcT : c < 2 := hc3 ▸ h3
        interval_cases c <;> omega
    rcases key with h | h | h
    · exact stepAvoidB (a := 1) (b := 2) (c := 0) lemma67 q6_2_344_l1_dec q6_2_344_l1_side (by decide +kernel) (by omega)
        (by omega) hM (by omega) (by omega) (by omega) (by omega)
    · exact stepAvoidB (a := 0) (b := 9) (c := 0) lemma67 q6_7_444444444_l6_dec q6_7_444444444_l6_side (by decide +kernel) (by omega)
        (by omega) hM (by omega) (by omega) (by omega) (by omega)
    · exact stepAvoidB (a := 0) (b := 4) (c := 1) lemma67 q6_4_44445_l3_dec q6_4_44445_l3_side (by decide +kernel) (by omega)
        (by omega) hM (by omega) (by omega) (by omega) (by omega)

/-- **V Lemma 68.** For `6 ≤ k ≤ n`, `n ≥ 10` and `M` a list of 3s, 4s and 5s with `ΣM = 6n - k`,
there is `J_n → M, k` whose `k`-cycle contains no pair `i`, `i + n` with `i ∈ {0, …, 6}`. (The
paper's "furthermore" for the 3-, 4- and 5-cycles is `SofG.sep_short`.) -/
theorem lemma68 {n k : ℕ} (hn : 10 ≤ n) (hk : 6 ≤ k) (hkn : k ≤ n) {M : List ℕ} (hM : Small M)
    (hs : M.sum + k = 6 * n) : HasLongP .s6 n k M := by
  by_cases h6 : k = 6
  · subst h6; exact (lemma65 (by omega) hM hs).long (by omega)
  · exact (lemma68_avoid n k (by omega) hkn M hM hs).long

/-- **V Lemma 69.** For `S = {1,2,3,4,5,7}`, `n ≥ 15`, `3 ≤ k ≤ n` and `M` a list of 3s, 4s and 5s
with `ΣM + k = 6n`, there is an `(M, k)`-decomposition of `⟨S⟩_n`. -/
theorem lemma69 {n : ℕ} [NeZero n] (hn : 15 ≤ n) {k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    {M : List ℕ} (hM : Small M) (hs : M.sum + k = 6 * n) :
    ∃ cs : List (List (ZMod n)), IsDecomp (circulant n {1, 2, 3, 4, 5, 7}) cs ∧
      (cs.map List.length).Perm (k :: M) := by
  have hbase : k ≤ 5 → HasDecomp .s6 n (k :: M) := by
    intro h5
    refine lemma64 n (k :: M) ?_ (by rw [List.sum_cons]; omega) (fun h => by omega)
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · omega
    · exact hM m hm
  have h := foldCirc (P := .s6) hn hM hbase (fun h6 => lemma68 (by omega) h6 hkn hM hs)
  rwa [differences_s6] at h

end Alspach.JFW.Sof6
