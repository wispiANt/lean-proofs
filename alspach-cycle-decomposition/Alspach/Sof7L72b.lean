module

public import Alspach.Sof7L72k17

@[expose] public section

/-! SOF S7 coverage trees (generated), continued: see Sof7L70.lean. -/

namespace Alspach.JFW.Sof7

open Alspach.JFW Alspach.JFW.SofM Alspach.JFW.SofG Alspach.JFW.SofGlue
open Alspach.JFW.Sof3 (Small sum_eq_counts length_eq_counts rep HasDecomp hasDecomp_of)

set_option maxHeartbeats 1000000 in
/-- **V Lemma 72.** For `8 ≤ k ≤ 17`, `n ≥ k` and `M` a list of 3s, 4s and 5s with `ΣM + k = 7n`,
there is `J_n → M, k∗`. -/
theorem lemma72 {k n : ℕ} (hk : 8 ≤ k) (hk' : k ≤ 17) (hn : k ≤ n) {M : List ℕ} (hM : Small M)
    (hs : M.sum + k = 7 * n) : HasStarP .s7 n k M := by
  interval_cases k
  · exact lemma72_k8 hn hM hs
  · exact lemma72_k9 hn hM hs
  · exact lemma72_k10 hn hM hs
  · exact lemma72_k11 hn hM hs
  · exact lemma72_k12 hn hM hs
  · exact lemma72_k13 hn hM hs
  · exact lemma72_k14 hn hM hs
  · exact lemma72_k15 hn hM hs
  · exact lemma72_k16 hn hM hs
  · exact lemma72_k17 hn hM hs

end Alspach.JFW.Sof7
