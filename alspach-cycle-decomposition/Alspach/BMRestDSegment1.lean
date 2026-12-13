module

public import Alspach.BMRestDSegment0

@[expose] public section

/-! BM `h = 1` rest: the triples, the small orders, `OneHamRest`. -/

namespace Alspach
namespace BMRest

open Finset BMT BMF BMDT BM4 BMH1

variable {n : ℕ} [NeZero n]
/-! ## Small orders: explicit triples (found by computer search) -/

theorem rest40 : DTPW 40 4 (insert 4 (Finset.Icc 9 19)) := by
  refine ⟨[(4, 15), (9, 13), (10, 14), (11, 12)], rfl, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> (unfold tgoodw wsum; decide)
  · simp only [tsetw, wsum]
    decide
  · ext s
    simp [dsetw, tsetw, wsum] <;> omega

theorem rest24 : DTPW 24 1 {5, 6, 11} := by
  refine ⟨[(5, 6)], rfl, ?_, List.pairwise_singleton _ _, ?_⟩
  · intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    unfold tgoodw wsum
    decide
  · ext s
    simp [dsetw, tsetw, wsum] <;> omega

theorem rest42 : DTPW 42 4 ({5, 6} ∪ Finset.Icc 11 20) := by
  refine ⟨[(5, 15), (6, 17), (11, 13), (12, 14)], rfl, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> (unfold tgoodw wsum; decide)
  · simp only [tsetw, wsum]
    decide
  · ext s
    simp [dsetw, tsetw, wsum] <;> omega

theorem rest48 : DTPW 48 5 (Finset.Icc 9 23) := by
  refine ⟨[(9, 16), (10, 17), (11, 18), (12, 14), (13, 15)], rfl, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> (unfold tgoodw wsum; decide)
  · simp only [tsetw, wsum]
    decide
  · ext s
    simp [dsetw, tsetw, wsum] <;> omega

theorem rest66 : DTPW 66 8 (Finset.Icc 9 32) := by
  refine ⟨[(9, 10), (11, 18), (12, 22), (13, 23), (14, 25), (15, 20), (16, 24), (17, 21)], rfl,
    ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold tgoodw wsum; decide)
  · simp only [tsetw, wsum]
    decide
  · ext s
    simp [dsetw, tsetw, wsum] <;> omega


end BMRest
end Alspach
