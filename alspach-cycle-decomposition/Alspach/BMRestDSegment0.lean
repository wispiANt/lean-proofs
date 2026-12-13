module

public import Alspach.BMRestC

@[expose] public section

/-! BM `h = 1` rest: the triples, the small orders, `OneHamRest`. -/

namespace Alspach
namespace BMRest

open Finset BMT BMF BMDT BM4 BMH1

variable {n : ℕ} [NeZero n]
/-! ## The triples -/

theorem dtpl_ext {a x : ℕ} {D : Finset ℕ} (hP : DTPW n x D) (ha : 5 ≤ a) (ha2 : 2 * (a + 2) < n)
    (hd : ∀ y ∈ D, y ≠ 1 ∧ y ≠ 3 ∧ y ≠ a - 1 ∧ y ≠ a ∧ y ≠ a + 1 ∧ y ≠ a + 2) :
    ∃ T, DTPL n ((1, a) :: (3, a - 1) :: T) ({1, 3, a - 1, a, a + 1, a + 2} ∪ D) := by
  obtain ⟨T, -, hT, hdj, hD⟩ := hP
  have g1 : tgoodw n (1, a) := tgoodw_nowrap (by norm_num) (by omega) (by omega) (by omega)
  have g2 : tgoodw n (3, a - 1) := tgoodw_nowrap (by norm_num) (by omega) (by omega) (by omega)
  have e1 : tsetw n (1, a) = {1, a, 1 + a} := tsetw_eq (p := (1, a)) (by dsimp only; omega)
  have e2 : tsetw n (3, a - 1) = {3, a - 1, 3 + (a - 1)} :=
    tsetw_eq (p := (3, a - 1)) (by dsimp only; omega)
  have hDq : ∀ q ∈ T, ∀ y ∈ tsetw n q, y ∈ D := fun q hq y hy => by rw [← hD]; exact tsetw_sub hq hy
  refine ⟨T, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact g1
    rcases List.mem_cons.1 hp with rfl | hp
    · exact g2
    · exact hT p hp
  · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ hdj)
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · rw [e1, e2, Finset.disjoint_left]
        intro y hy hy'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy hy'
        omega
      · rw [e1, Finset.disjoint_left]
        intro y hy hy'
        have := hd y (hDq q hq y hy')
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        omega
    · intro q hq
      rw [e2, Finset.disjoint_left]
      intro y hy hy'
      have := hd y (hDq q hq y hy')
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      omega
  · simp only [dsetw]
    rw [e1, e2, hD]
    ext y
    by_cases hy : y ∈ D <;>
      simp only [hy, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_true,
        or_false] <;> omega

/-- Perfect Langford, defect 4, order `4k`: `{4, ..., 12k + 3}`. -/
theorem dtpw_p4 {k : ℕ} (hk : 2 ≤ k) (hn : 2 * (12 * k + 3) < n) :
    DTPW n (4 * k) (Finset.Icc 4 (12 * k + 3)) := by
  obtain ⟨pos, hp⟩ := BMSimp.lh_of_perfect (Langford.fam_P_4_0 (4 * k) (by omega) (by omega))
  have h := dtp_langford (by norm_num) (by omega) hp
  rw [show 4 + 3 * (4 * k) - 1 = 12 * k + 3 by omega] at h
  exact dtpw_of_dtp h hn

/-- Perfect Langford, defect 5, order `M ≡ 0, 1 (mod 4)`, `M ≥ 9`: `{5, ..., 3M + 4}`. -/
theorem dtpw_p5 {M : ℕ} (hM : 9 ≤ M) (hr : M % 4 = 0 ∨ M % 4 = 1) (hn : 2 * (3 * M + 4) < n) :
    DTPW n M (Finset.Icc 5 (3 * M + 4)) := by
  have hp : ∃ pos, IsLangford M 5 pos := by
    rcases hr with h | h
    · exact BMSimp.lh_of_perfect (Langford.fam_P_5_0 M hM h)
    · exact BMSimp.lh_of_perfect (Langford.fam_P_5_1 M hM h)
  obtain ⟨pos, hp⟩ := hp
  have h := dtp_langford (by norm_num) (by omega) hp
  rw [show 5 + 3 * M - 1 = 3 * M + 4 by omega] at h
  exact dtpw_of_dtp h hn

/-- Gadget A from a triple partition `D` of the rest. -/
theorem headA {a x : ℕ} {D : Finset ℕ} (hn : 8 ≤ n) (h6 : n % 6 = 4) (hP : DTPW n x D)
    (ha : 5 ≤ a) (ha2 : 2 * (a + 2) < n)
    (hd : ∀ y ∈ D, y ≠ 1 ∧ y ≠ 3 ∧ y ≠ a - 1 ∧ y ≠ a ∧ y ≠ a + 1 ∧ y ≠ a + 2)
    (hS : {1, 3, a - 1, a, a + 1, a + 2} ∪ D = Finset.Icc 1 (n / 2 - 1) \ {2}) : Head n := by
  obtain ⟨T, hT⟩ := dtpl_ext hP ha ha2 hd
  exact gadgetA hn (by omega) hT (by omega) ha2 hS

/-- Gadget B from a triple partition `D` of the rest. -/
theorem headB {a x : ℕ} {D : Finset ℕ} (hn : 18 ≤ n) (h6 : n % 6 = 0) (hP : DTPW n x D)
    (ha : 5 ≤ a) (ha2 : 2 * (a + 2) < n)
    (hd : ∀ y ∈ D, y ≠ 1 ∧ y ≠ 3 ∧ y ≠ a - 1 ∧ y ≠ a ∧ y ≠ a + 1 ∧ y ≠ a + 2)
    (hS : {1, 3, a - 1, a, a + 1, a + 2} ∪ D = Finset.Icc 1 (n / 2 - 1) \ {2, 4}) : Head n := by
  obtain ⟨T, hT⟩ := dtpl_ext hP ha ha2 hd
  exact gadgetB hn h6 hT (by omega) ha2 hS

/-! ## Every `n ≡ 0, 16, 18 (mod 24)` -/

theorem head_16 {k : ℕ} (hk : 2 ≤ k) (hn : n = 24 * k + 16) : Head n :=
  headA (a := 12 * k + 5) (by omega) (by omega) (dtpw_p4 hk (by omega)) (by omega) (by omega)
    (by intro y hy; rw [Finset.mem_Icc] at hy; omega)
    (by ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_Icc, Finset.mem_sdiff]; omega)

theorem head_0 {k : ℕ} (hk : 3 ≤ k) (hn : n = 24 * k) : Head n :=
  headB (a := 12 * k - 3) (by omega) (by omega)
    (dtpw_p5 (M := 4 * k - 3) (by omega) (Or.inr (by omega)) (by omega)) (by omega) (by omega)
    (by intro y hy; rw [Finset.mem_Icc] at hy; omega)
    (by ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_Icc, Finset.mem_sdiff]; omega)

theorem head_18 {k : ℕ} (hk : 3 ≤ k) (hn : n = 24 * k + 18) : Head n :=
  headB (a := 12 * k + 6) (by omega) (by omega)
    (dtpw_p5 (M := 4 * k) (by omega) (Or.inl (by omega)) (by omega)) (by omega) (by omega)
    (by intro y hy; rw [Finset.mem_Icc] at hy; omega)
    (by ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_Icc, Finset.mem_sdiff]; omega)


end BMRest
end Alspach
