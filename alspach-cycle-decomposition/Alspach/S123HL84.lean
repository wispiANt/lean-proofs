module

public import Alspach.S123HL84Cover0
public import Alspach.S123HL84Cover1
public import Alspach.S123HL84Cover2
public import Alspach.S123HL84Cover3
public import Alspach.S123HL84Cover4
public import Alspach.S123HL84Cover5
public import Alspach.S123HL84Cover6

@[expose] public section

namespace Alspach.JFW.S123H
open Alspach.JFW Alspach.JFW.Sof3
theorem coverRow_ok (n : ℕ) (hn : n < 33) : coverRow n = true := by
  interval_cases n
  · exact coverRow_0
  · exact coverRow_1
  · exact coverRow_2
  · exact coverRow_3
  · exact coverRow_4
  · exact coverRow_5
  · exact coverRow_6
  · exact coverRow_7
  · exact coverRow_8
  · exact coverRow_9
  · exact coverRow_10
  · exact coverRow_11
  · exact coverRow_12
  · exact coverRow_13
  · exact coverRow_14
  · exact coverRow_15
  · exact coverRow_16
  · exact coverRow_17
  · exact coverRow_18
  · exact coverRow_19
  · exact coverRow_20
  · exact coverRow_21
  · exact coverRow_22
  · exact coverRow_23
  · exact coverRow_24
  · exact coverRow_25
  · exact coverRow_26
  · exact coverRow_27
  · exact coverRow_28
  · exact coverRow_29
  · exact coverRow_30
  · exact coverRow_31
  · exact coverRow_32

theorem cover_chk {n k a b : ℕ} (h1 : n < 33) (h2 : k < 33) (h3 : a < 13) (h4 : b < 10)
    (g1 : 6 ≤ n) (g2 : 6 ≤ k) (g3 : n ≤ k + 5) (g4 : k ≤ n) (g5 : 3 * a + 4 * b + k ≤ 2 * n)
    (g6 : (2 * n - k - 3 * a - 4 * b) % 5 = 0) :
    Route n k a b ((2 * n - k - 3 * a - 4 * b) / 5) ∨
      (n, k, a, b, (2 * n - k - 3 * a - 4 * b) / 5) ∈ tab := by
  have h := coverRow_ok n h1
  simp only [coverRow, List.all_eq_true, List.mem_range] at h
  have := h k h2 a h3 b h4
  simpa [g1, g2, g3, g4, g5, g6] using this

/-- **V Lemma 84** (with the cases `M = 3^odd` that V's proof misses, S123HDataGap). For
`6 ≤ n ≤ 32`, `k ≥ 6`, `n - 5 ≤ k ≤ n` and `M` a list of 3s, 4s and 5s with `ΣM = 2n - k`, there
is `J_n → M, k, nH` in which no cycle contains both `i` and `i + n` (`i ∈ {0, 1, 2}`). -/
theorem lemma84 {n k : ℕ} (hn : 6 ≤ n) (hn' : n ≤ 32) (hk : 6 ≤ k) (hj : n ≤ k + 5) (hkn : k ≤ n)
    {M : List ℕ} (hM : Small M) (hs : M.sum + k = 2 * n) : HasJH n k M := by
  have hc := sum_eq_counts hM
  refine HasJH.perm ?_ (rep_counts hM).symm
  generalize M.count 3 = a at hc ⊢
  generalize M.count 4 = b at hc ⊢
  generalize M.count 5 = c at hc ⊢
  have hcv := cover_chk (n := n) (k := k) (a := a) (b := b) (by omega) (by omega) (by omega)
    (by omega) hn hk hj hkn (by omega) (by omega)
  rw [show (2 * n - k - 3 * a - 4 * b) / 5 = c by omega] at hcv
  rcases hcv with h | h
  · exact route_sound h (by omega) hk hkn
  · exact tab_ok _ h

end Alspach.JFW.S123H
