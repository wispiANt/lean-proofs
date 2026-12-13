module

public import Alspach.BMRestDSegment1

@[expose] public section

/-! BM `h = 1` rest: the triples, the small orders, `OneHamRest`. -/

namespace Alspach
namespace BMRest

open Finset BMT BMF BMDT BM4 BMH1

variable {n : ℕ} [NeZero n]
theorem head_small (hn : n = 16 ∨ n = 18 ∨ n = 24 ∨ n = 40 ∨ n = 42 ∨ n = 48 ∨ n = 66) :
    Head n := by
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine headA (a := 5) (D := ∅) (by norm_num) (by norm_num) dtpw_nil (by norm_num)
      (by norm_num) (by simp) ?_
    ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc,
      Finset.mem_sdiff, Finset.union_empty]; omega
  · refine headB (a := 6) (D := ∅) (by norm_num) (by norm_num) dtpw_nil (by norm_num)
      (by norm_num) (by simp) ?_
    ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc,
      Finset.mem_sdiff, Finset.union_empty]; omega
  · refine headB (a := 8) (by norm_num) (by norm_num) rest24 (by norm_num) (by norm_num) ?_ ?_
    · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; omega
    · ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Icc, Finset.mem_sdiff]; omega
  · refine headA (a := 6) (by norm_num) (by norm_num) rest40 (by norm_num) (by norm_num) ?_ ?_
    · intro y hy; simp only [Finset.mem_insert, Finset.mem_Icc] at hy; omega
    · ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Icc, Finset.mem_sdiff]; omega
  · refine headB (a := 8) (by norm_num) (by norm_num) rest42 (by norm_num) (by norm_num) ?_ ?_
    · intro y hy; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Icc] at hy; omega
    · ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Icc, Finset.mem_sdiff]; omega
  · refine headB (a := 6) (by norm_num) (by norm_num) rest48 (by norm_num) (by norm_num) ?_ ?_
    · intro y hy; simp only [Finset.mem_Icc] at hy; omega
    · ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Icc, Finset.mem_sdiff]; omega
  · refine headB (a := 6) (by norm_num) (by norm_num) rest66 (by norm_num) (by norm_num) ?_ ?_
    · intro y hy; simp only [Finset.mem_Icc] at hy; omega
    · ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Icc, Finset.mem_sdiff]; omega


end BMRest
end Alspach
