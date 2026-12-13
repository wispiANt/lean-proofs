module

public import SarvateZhang.KernelLift
public import SarvateZhang.Kernels.Order8

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace SarvateZhang

-- Generated finite certificate data and their verification.
private def cone_8_1_generators : List (ℕ × ℕ) := [(1, 5), (3, 3), (5, 1), (7, 5), (9, 3), (11, 7), (13, 5), (15, 3), (17, 7), (19, 5), (21, 9), (23, 7), (25, 5), (27, 9), (29, 7), (31, 11), (33, 9), (35, 7), (37, 11), (39, 9), (41, 13), (43, 11), (45, 9), (47, 13), (49, 11), (51, 15), (53, 13), (55, 11), (56, 10), (0, 6)]

private theorem cone_8_1_generators_checked :
    ∀ g ∈ cone_8_1_generators, NewPairPartition g.2 8 g.1 (· = .star) := by
  intro g hg
  simp only [cone_8_1_generators, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact kernel_8_1_1_5
  · exact kernel_8_1_3_3
  · exact kernel_8_1_5_1
  · exact kernel_8_1_7_5
  · exact kernel_8_1_9_3
  · exact kernel_8_1_11_7
  · exact kernel_8_1_13_5
  · exact kernel_8_1_15_3
  · exact kernel_8_1_17_7
  · exact kernel_8_1_19_5
  · exact kernel_8_1_21_9
  · exact kernel_8_1_23_7
  · exact kernel_8_1_25_5
  · exact kernel_8_1_27_9
  · exact kernel_8_1_29_7
  · exact kernel_8_1_31_11
  · exact kernel_8_1_33_9
  · exact kernel_8_1_35_7
  · exact kernel_8_1_37_11
  · exact kernel_8_1_39_9
  · exact kernel_8_1_41_13
  · exact kernel_8_1_43_11
  · exact kernel_8_1_45_9
  · exact kernel_8_1_47_13
  · exact kernel_8_1_49_11
  · exact kernel_8_1_51_15
  · exact kernel_8_1_53_13
  · exact kernel_8_1_55_11
  · exact kernel_8_1_56_10
  · exact kernel_8_1_0_6

private def cone_8_1_plans0 : List (List ℕ) := []

private theorem cone_8_1_check0 :
    ∀ m : Fin 56, m.val % 2 = 0 % 2 →
      5 * m.val ≤ 28 * 0 →
      (5 * m.val) % 3 = (28 * 0) % 3 →
      m.val % 2 = 1 ∧ 0 % 2 = 1 →
      KernelCombination cone_8_1_generators (cone_8_1_plans0.getD m.val []) m.val 0 := by
  decide +kernel

private def cone_8_1_plans1 : List (List ℕ) := [[], [], [], [], [], [2]]

private theorem cone_8_1_check1 :
    ∀ m : Fin 56, m.val % 2 = 1 % 2 →
      5 * m.val ≤ 28 * 1 →
      (5 * m.val) % 3 = (28 * 1) % 3 →
      m.val % 2 = 1 ∧ 1 % 2 = 1 →
      KernelCombination cone_8_1_generators (cone_8_1_plans1.getD m.val []) m.val 1 := by
  decide +kernel

private def cone_8_1_plans2 : List (List ℕ) := [[], [], [], [], [], [], [], [], [], [], [2, 2]]

private theorem cone_8_1_check2 :
    ∀ m : Fin 56, m.val % 2 = 2 % 2 →
      5 * m.val ≤ 28 * 2 →
      (5 * m.val) % 3 = (28 * 2) % 3 →
      m.val % 2 = 1 ∧ 2 % 2 = 1 →
      KernelCombination cone_8_1_generators (cone_8_1_plans2.getD m.val []) m.val 2 := by
  decide +kernel

private def cone_8_1_plans3 : List (List ℕ) := [[], [], [], [1], [], [], [], [], [], [4], [], [], [], [], [], [2, 2, 2]]

private theorem cone_8_1_check3 :
    ∀ m : Fin 56, m.val % 2 = 3 % 2 →
      5 * m.val ≤ 28 * 3 →
      (5 * m.val) % 3 = (28 * 3) % 3 →
      m.val % 2 = 1 ∧ 3 % 2 = 1 →
      KernelCombination cone_8_1_generators (cone_8_1_plans3.getD m.val []) m.val 3 := by
  decide +kernel

private def cone_8_1_plans4 : List (List ℕ) := [[], [], [], [], [], [], [], [], [1, 2], [], [], [], [], [], [2, 4], [],
  [], [], [], [], [2, 2, 2, 2]]

private theorem cone_8_1_check4 :
    ∀ m : Fin 56, m.val % 2 = 4 % 2 →
      5 * m.val ≤ 28 * 4 →
      (5 * m.val) % 3 = (28 * 4) % 3 →
      m.val % 2 = 1 ∧ 4 % 2 = 1 →
      KernelCombination cone_8_1_generators (cone_8_1_plans4.getD m.val []) m.val 4 := by
  decide +kernel

private def cone_8_1_plans5 : List (List ℕ) := [[], [0], [], [], [], [], [], [3], [], [], [], [], [], [1, 2, 2], [], [],
  [], [], [], [2, 2, 4], [], [], [], [], [], [2, 2, 2, 2, 2]]

private theorem cone_8_1_check5 :
    ∀ m : Fin 56, m.val % 2 = 5 % 2 →
      5 * m.val ≤ 28 * 5 →
      (5 * m.val) % 3 = (28 * 5) % 3 →
      m.val % 2 = 1 ∧ 5 % 2 = 1 →
      KernelCombination cone_8_1_generators (cone_8_1_plans5.getD m.val []) m.val 5 := by
  decide +kernel

private def cone_8_1_plans6 : List (List ℕ) := [[29], [], [], [], [], [], [0, 2], [], [], [], [], [], [1, 4], [], [], [],
  [], [], [1, 2, 2, 2], [], [], [], [], [], [2, 2, 2, 4], [], [], [], [], [], [2, 2, 2, 2, 2, 2]]

private theorem cone_8_1_check6 :
    ∀ m : Fin 56, m.val % 2 = 6 % 2 →
      5 * m.val ≤ 28 * 6 →
      (5 * m.val) % 3 = (28 * 6) % 3 →
      m.val % 2 = 1 ∧ 6 % 2 = 1 →
      KernelCombination cone_8_1_generators (cone_8_1_plans6.getD m.val []) m.val 6 := by
  decide +kernel

private def cone_8_1_plans7 : List (List ℕ) := [[], [], [], [], [], [2, 29], [], [], [], [], [], [0, 2, 2], [], [], [], [],
  [], [1, 2, 4], [], [], [], [], [], [1, 2, 2, 2, 2], [], [], [], [], [], [2, 2, 2, 2, 4], [], [],
  [], [], [], [2, 2, 2, 2, 2, 2, 2]]

private theorem cone_8_1_check7 :
    ∀ m : Fin 56, m.val % 2 = 7 % 2 →
      5 * m.val ≤ 28 * 7 →
      (5 * m.val) % 3 = (28 * 7) % 3 →
      m.val % 2 = 1 ∧ 7 % 2 = 1 →
      KernelCombination cone_8_1_generators (cone_8_1_plans7.getD m.val []) m.val 7 := by
  decide +kernel

private def cone_8_1_plans8 : List (List ℕ) := [[], [], [], [], [0, 1], [], [], [], [], [], [0, 4], [], [], [], [], [],
  [0, 2, 2, 2], [], [], [], [], [], [1, 2, 2, 4], [], [], [], [], [], [1, 2, 2, 2, 2, 2], [], [], [],
  [], [], [2, 2, 2, 2, 2, 4], [], [], [], [], [], [2, 2, 2, 2, 2, 2, 2, 2]]

private theorem cone_8_1_check8 :
    ∀ m : Fin 56, m.val % 2 = 8 % 2 →
      5 * m.val ≤ 28 * 8 →
      (5 * m.val) % 3 = (28 * 8) % 3 →
      m.val % 2 = 1 ∧ 8 % 2 = 1 →
      KernelCombination cone_8_1_generators (cone_8_1_plans8.getD m.val []) m.val 8 := by
  decide +kernel

private def cone_8_1_plans9 : List (List ℕ) := [[], [], [], [1, 29], [], [], [], [], [], [0, 1, 2], [], [], [], [], [], [0, 2, 4],
  [], [], [], [], [], [0, 2, 2, 2, 2], [], [], [], [], [], [1, 2, 2, 2, 4], [], [], [], [],
  [], [1, 2, 2, 2, 2, 2, 2], [], [], [], [], [], [2, 2, 2, 2, 2, 2, 4], [], [], [], [], [], [2, 2, 2, 2, 2, 2, 2, 2, 2]]

private theorem cone_8_1_check9 :
    ∀ m : Fin 56, m.val % 2 = 9 % 2 →
      5 * m.val ≤ 28 * 9 →
      (5 * m.val) % 3 = (28 * 9) % 3 →
      m.val % 2 = 1 ∧ 9 % 2 = 1 →
      KernelCombination cone_8_1_generators (cone_8_1_plans9.getD m.val []) m.val 9 := by
  decide +kernel

private def cone_8_1_plans10 : List (List ℕ) := [[], [], [0, 0], [], [], [], [], [], [0, 3], [], [], [], [], [], [0, 1, 2, 2], [],
  [], [], [], [], [0, 2, 2, 4], [], [], [], [], [], [0, 2, 2, 2, 2, 2], [], [], [], [], [],
  [1, 2, 2, 2, 2, 4], [], [], [], [], [], [1, 2, 2, 2, 2, 2, 2, 2], [], [], [], [], [], [2, 2, 2, 2, 2, 2, 2, 4], [], [], [],
  [], [], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]]

private theorem cone_8_1_check10 :
    ∀ m : Fin 56, m.val % 2 = 10 % 2 →
      5 * m.val ≤ 28 * 10 →
      (5 * m.val) % 3 = (28 * 10) % 3 →
      m.val % 2 = 1 ∧ 10 % 2 = 1 →
      KernelCombination cone_8_1_generators (cone_8_1_plans10.getD m.val []) m.val 10 := by
  decide +kernel

private def cone_8_1_plans11 : List (List ℕ) := [[], [0, 29], [], [], [], [], [], [0, 0, 2], [], [], [], [], [], [0, 1, 4], [], [],
  [], [], [], [0, 1, 2, 2, 2], [], [], [], [], [], [0, 2, 2, 2, 4], [], [], [], [], [], [0, 2, 2, 2, 2, 2, 2],
  [], [], [], [], [], [1, 2, 2, 2, 2, 2, 4], [], [], [], [], [], [1, 2, 2, 2, 2, 2, 2, 2, 2], [], [], [], [],
  [], [2, 2, 2, 2, 2, 2, 2, 2, 4], [], [], [], [], [], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]]

private theorem cone_8_1_check11 :
    ∀ m : Fin 56, m.val % 2 = 11 % 2 →
      5 * m.val ≤ 28 * 11 →
      (5 * m.val) % 3 = (28 * 11) % 3 →
      m.val % 2 = 1 ∧ 11 % 2 = 1 →
      KernelCombination cone_8_1_generators (cone_8_1_plans11.getD m.val []) m.val 11 := by
  decide +kernel

private def cone_8_1_plans12 : List (List ℕ) := [[29, 29], [], [], [], [], [], [0, 2, 29], [], [], [], [], [], [0, 0, 2, 2], [], [], [],
  [], [], [0, 1, 2, 4], [], [], [], [], [], [0, 1, 2, 2, 2, 2], [], [], [], [], [], [0, 2, 2, 2, 2, 4], [],
  [], [], [], [], [0, 2, 2, 2, 2, 2, 2, 2], [], [], [], [], [], [1, 2, 2, 2, 2, 2, 2, 4], [], [], [], [], [],
  [1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [], [], [], [], [], [2, 2, 2, 2, 2, 2, 2, 2, 2, 4]]

private theorem cone_8_1_check12 :
    ∀ m : Fin 56, m.val % 2 = 12 % 2 →
      5 * m.val ≤ 28 * 12 →
      (5 * m.val) % 3 = (28 * 12) % 3 →
      m.val % 2 = 1 ∧ 12 % 2 = 1 →
      KernelCombination cone_8_1_generators (cone_8_1_plans12.getD m.val []) m.val 12 := by
  decide +kernel

private def cone_8_1_plans13 : List (List ℕ) := [[], [], [], [], [], [0, 0, 1], [], [], [], [], [], [0, 0, 4], [], [], [], [],
  [], [0, 0, 2, 2, 2], [], [], [], [], [], [0, 1, 2, 2, 4], [], [], [], [], [], [0, 1, 2, 2, 2, 2, 2], [], [],
  [], [], [], [0, 2, 2, 2, 2, 2, 4], [], [], [], [], [], [0, 2, 2, 2, 2, 2, 2, 2, 2], [], [], [], [], [], [1, 2, 2, 2, 2, 2, 2, 2, 4],
  [], [], [], [], [], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]]

private theorem cone_8_1_check13 :
    ∀ m : Fin 56, m.val % 2 = 13 % 2 →
      5 * m.val ≤ 28 * 13 →
      (5 * m.val) % 3 = (28 * 13) % 3 →
      m.val % 2 = 1 ∧ 13 % 2 = 1 →
      KernelCombination cone_8_1_generators (cone_8_1_plans13.getD m.val []) m.val 13 := by
  decide +kernel

private def cone_8_1_plans14 : List (List ℕ) := [[], [], [], [], [0, 1, 29], [], [], [], [], [], [0, 0, 1, 2], [], [], [], [], [],
  [0, 0, 2, 4], [], [], [], [], [], [0, 0, 2, 2, 2, 2], [], [], [], [], [], [0, 1, 2, 2, 2, 4], [], [], [],
  [], [], [0, 1, 2, 2, 2, 2, 2, 2], [], [], [], [], [], [0, 2, 2, 2, 2, 2, 2, 4], [], [], [], [], [], [0, 2, 2, 2, 2, 2, 2, 2, 2, 2], [],
  [], [], [], [], [1, 2, 2, 2, 2, 2, 2, 2, 2, 4]]

private theorem cone_8_1_check14 :
    ∀ m : Fin 56, m.val % 2 = 14 % 2 →
      5 * m.val ≤ 28 * 14 →
      (5 * m.val) % 3 = (28 * 14) % 3 →
      m.val % 2 = 1 ∧ 14 % 2 = 1 →
      KernelCombination cone_8_1_generators (cone_8_1_plans14.getD m.val []) m.val 14 := by
  decide +kernel

private def cone_8_1_plans15 : List (List ℕ) := [[], [], [], [0, 0, 0], [], [], [], [], [], [0, 0, 3], [], [], [], [], [], [0, 0, 1, 2, 2],
  [], [], [], [], [], [0, 0, 2, 2, 4], [], [], [], [], [], [0, 0, 2, 2, 2, 2, 2], [], [], [], [],
  [], [0, 1, 2, 2, 2, 2, 4], [], [], [], [], [], [0, 1, 2, 2, 2, 2, 2, 2, 2], [], [], [], [], [], [0, 2, 2, 2, 2, 2, 2, 2, 4], [], [],
  [], [], [], [0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]]

private theorem cone_8_1_check15 :
    ∀ m : Fin 56, m.val % 2 = 15 % 2 →
      5 * m.val ≤ 28 * 15 →
      (5 * m.val) % 3 = (28 * 15) % 3 →
      m.val % 2 = 1 ∧ 15 % 2 = 1 →
      KernelCombination cone_8_1_generators (cone_8_1_plans15.getD m.val []) m.val 15 := by
  decide +kernel

theorem cone_8_1 (m k : ℕ) (hpar : m % 2 = k % 2)
    (hcost : 5 * m ≤ 28 * k)
    (hmod : (5 * m) % 3 = (28 * k) % 3) (hI : m % 2 = 1 ∧ k % 2 = 1) :
    NewPairPartition k 8 m (· = .star) := by
  refine newPairPartition_of_box_invariant (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) kernel_8_1_56_10
    kernel_8_1_0_6 (fun m k => m % 2 = 1 ∧ k % 2 = 1)
    (by intro a b ha hb hi; omega) (by intro a b hb hi; omega) ?_ m k hpar hcost hmod hI
  intro m k hm hk hp hb hmod hI
  let j : Fin 16 := ⟨k, hk⟩
  change m % 2 = j.val % 2 at hp
  change 5 * m ≤ 28 * j.val at hb
  change (5 * m) % 3 = (28 * j.val) % 3 at hmod
  change m % 2 = 1 ∧ j.val % 2 = 1 at hI
  change NewPairPartition j.val 8 m (· = .star)
  clear_value j
  fin_cases j
  · exact (cone_8_1_check0 ⟨m, hm⟩ hp hb hmod hI).partition cone_8_1_generators_checked
  · exact (cone_8_1_check1 ⟨m, hm⟩ hp hb hmod hI).partition cone_8_1_generators_checked
  · exact (cone_8_1_check2 ⟨m, hm⟩ hp hb hmod hI).partition cone_8_1_generators_checked
  · exact (cone_8_1_check3 ⟨m, hm⟩ hp hb hmod hI).partition cone_8_1_generators_checked
  · exact (cone_8_1_check4 ⟨m, hm⟩ hp hb hmod hI).partition cone_8_1_generators_checked
  · exact (cone_8_1_check5 ⟨m, hm⟩ hp hb hmod hI).partition cone_8_1_generators_checked
  · exact (cone_8_1_check6 ⟨m, hm⟩ hp hb hmod hI).partition cone_8_1_generators_checked
  · exact (cone_8_1_check7 ⟨m, hm⟩ hp hb hmod hI).partition cone_8_1_generators_checked
  · exact (cone_8_1_check8 ⟨m, hm⟩ hp hb hmod hI).partition cone_8_1_generators_checked
  · exact (cone_8_1_check9 ⟨m, hm⟩ hp hb hmod hI).partition cone_8_1_generators_checked
  · exact (cone_8_1_check10 ⟨m, hm⟩ hp hb hmod hI).partition cone_8_1_generators_checked
  · exact (cone_8_1_check11 ⟨m, hm⟩ hp hb hmod hI).partition cone_8_1_generators_checked
  · exact (cone_8_1_check12 ⟨m, hm⟩ hp hb hmod hI).partition cone_8_1_generators_checked
  · exact (cone_8_1_check13 ⟨m, hm⟩ hp hb hmod hI).partition cone_8_1_generators_checked
  · exact (cone_8_1_check14 ⟨m, hm⟩ hp hb hmod hI).partition cone_8_1_generators_checked
  · exact (cone_8_1_check15 ⟨m, hm⟩ hp hb hmod hI).partition cone_8_1_generators_checked

end SarvateZhang
