module

public import Alspach.Sof7L73

@[expose] public section

/-!
# SOF, strip `S = {1,2,3,4,5,6,7}`: V Lemmas 74 and 75 (arXiv:1204.3709, §6.1.5, pp. 42-43)

* `lemma74`: `J_n → M, k` for `6 ≤ k ≤ n` with the `k`-cycle holding no pair `i`, `i + n`
  (`i ∈ {0, …, 6}`): Lemma 71 for `k ∈ {6, 7}` (its cycle lies on `{0, …, 9}`, so `n ≥ 10`; V's Lemma 71
  needs `n ≥ k + 1` anyway), `lemma74_avoid` for `k ≥ 8`;
* `lemma75`: the `(M, k)`-decomposition of `⟨{1,…,7}⟩_n` for `n ≥ 15` (`SofG.foldCirc`).
V's statement of Lemma 75 prints `S = {1, 2, 3}`; its proof and §6.1.5 are about `S = {1, …, 7}`.
-/

namespace Alspach.JFW.Sof7

open Alspach.JFW Alspach.JFW.SofM Alspach.JFW.SofG Alspach.JFW.SofGlue
open Alspach.JFW.Sof3 (Small sum_eq_counts HasDecomp)

/-- **V Lemma 74.** For `6 ≤ k ≤ n` (and `n ≥ 10` when `k ≤ 7`) and `M` a list of 3s, 4s and 5s with
`ΣM = 7n - k`, there is `J_n → M, k` whose `k`-cycle contains no pair `i`, `i + n` with
`i ∈ {0, …, 6}`. (The paper's "furthermore" for the 3-, 4- and 5-cycles is `SofG.sep_short`.) -/
theorem lemma74 {n k : ℕ} (hk : 6 ≤ k) (hkn : k ≤ n) (h7 : k ≤ 7 → 10 ≤ n) {M : List ℕ}
    (hM : Small M) (hs : M.sum + k = 7 * n) : HasLongP .s7 n k M := by
  by_cases h8 : k ≤ 7
  · have h10 := h7 h8
    exact (lemma71 hk h8 (by omega) hM hs).long (by omega)
  · exact (lemma74_avoid n k (by omega) hkn M hM hs).long

/-- **V Lemma 75.** For `S = {1,…,7}`, `n ≥ 15`, `3 ≤ k ≤ n` and `M` a list of 3s, 4s and 5s with
`ΣM + k = 7n`, there is an `(M, k)`-decomposition of `⟨S⟩_n`. -/
theorem lemma75 {n : ℕ} [NeZero n] (hn : 15 ≤ n) {k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    {M : List ℕ} (hM : Small M) (hs : M.sum + k = 7 * n) :
    ∃ cs : List (List (ZMod n)), IsDecomp (circulant n {1, 2, 3, 4, 5, 6, 7}) cs ∧
      (cs.map List.length).Perm (k :: M) := by
  have hbase : k ≤ 5 → HasDecomp .s7 n (k :: M) := by
    intro h5
    have hkM : Small (k :: M) := by
      intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · omega
      · exact hM m hm
    have hc := sum_eq_counts hkM
    have hsum : (k :: M).sum = 7 * n := by rw [List.sum_cons]; omega
    refine lemma70 n (k :: M) hkM hsum ?_
    unfold Ok7; omega
  have h := foldCirc (P := .s7) hn hM hbase (fun h6 => lemma74 h6 hkn (fun _ => by omega) hM hs)
  rwa [differences_s7] at h

end Alspach.JFW.Sof7
