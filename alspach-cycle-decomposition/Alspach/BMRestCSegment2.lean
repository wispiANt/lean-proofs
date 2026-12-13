module

public import Alspach.BMRestCSegment1

@[expose] public section

/-! BM `h = 1` rest: gadget B, the cover of differences 2 and 4. -/

namespace Alspach
namespace BMRest

open Finset BMT BMF BMDT BM4 BMH1

variable {n : ℕ} [NeZero n]
set_option maxHeartbeats 4000000 in
theorem vB_cov4 {a : ℕ} (hn : 18 ≤ n) (h6 : n % 6 = 0) (x : ℕ) (hx : x < n) :
    s(((x : ℕ) : ZMod n), ((x + 4 : ℕ) : ZMod n)) ∈ edgesOf (u1 n a :: u2 n a :: (tris n (QB n) ++ [BM31.hl n (vB n)])) := by
  have hx6 : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by omega
  rcases hx6 with h | h | h | h | h | h
  · refine cv_H (x / 2) (by omega) (by omega) (Or.inl ⟨?_, ?_⟩)
    · rw [show vB n (x / 2) = x by unfold vB; split_ifs <;> first | contradiction | omega]
      unfold cg; omega
    · rw [show vB n (x / 2 + 1) = x + 4 by unfold vB; split_ifs <;> first | contradiction | omega]
      unfold cg; omega
  · exact cv_Q1 (x / 6) (by omega) (by unfold cg; omega)
  · exact cv_Q2 (x / 6) (by omega) (by unfold cg; omega)
  · by_cases h3 : x = n - 3
    · refine cv_H (n - 2) (by omega) (by omega) (Or.inl ⟨?_, ?_⟩)
      · rw [show vB n (n - 2) = x by unfold vB; split_ifs <;> first | contradiction | omega]
        unfold cg; omega
      · rw [show vB n (n - 2 + 1) = 1 by unfold vB; split_ifs <;> first | contradiction | omega]
        unfold cg; omega
    · refine cv_H (n / 2 + x / 2) (by omega) (by omega) (Or.inl ⟨?_, ?_⟩)
      · rw [show vB n (n / 2 + x / 2) = x by
          unfold vB; split_ifs <;> first | contradiction | omega]
        unfold cg; omega
      · rw [show vB n (n / 2 + x / 2 + 1) = x + 4 by
          unfold vB; split_ifs <;> first | contradiction | omega]
        unfold cg; omega
  · by_cases h2 : x = n - 2
    · refine cv_H (n / 2 - 2) (by omega) (by omega) (Or.inl ⟨?_, ?_⟩)
      · rw [show vB n (n / 2 - 2) = x by unfold vB; split_ifs <;> first | contradiction | omega]
        unfold cg; omega
      · rw [show vB n (n / 2 - 2 + 1) = 2 by
          unfold vB; split_ifs <;> first | contradiction | omega]
        unfold cg; omega
    · refine cv_H (x / 2 - 1) (by omega) (by omega) (Or.inl ⟨?_, ?_⟩)
      · rw [show vB n (x / 2 - 1) = x by unfold vB; split_ifs <;> first | contradiction | omega]
        unfold cg; omega
      · rw [show vB n (x / 2 - 1 + 1) = x + 4 by
          unfold vB; split_ifs <;> first | contradiction | omega]
        unfold cg; omega
  · by_cases h1 : x = n - 1
    · refine cv_H (n / 2) (by omega) (by omega) (Or.inl ⟨?_, ?_⟩)
      · rw [show vB n (n / 2) = x by unfold vB; split_ifs <;> first | contradiction | omega]
        unfold cg; omega
      · rw [show vB n (n / 2 + 1) = 3 by unfold vB; split_ifs <;> first | contradiction | omega]
        unfold cg; omega
    · refine cv_H (n / 2 + 1 + x / 2) (by omega) (by omega) (Or.inl ⟨?_, ?_⟩)
      · rw [show vB n (n / 2 + 1 + x / 2) = x by
          unfold vB; split_ifs <;> first | contradiction | omega]
        unfold cg; omega
      · rw [show vB n (n / 2 + 1 + x / 2 + 1) = x + 4 by
          unfold vB; split_ifs <;> first | contradiction | omega]
        unfold cg; omega


end BMRest
end Alspach
