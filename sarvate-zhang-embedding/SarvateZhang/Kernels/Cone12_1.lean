module

public import SarvateZhang.KernelLift
public import SarvateZhang.Kernels.Order12

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace SarvateZhang

-- Generated finite certificate data and their verification.
private def cone_12_1_generators : List (ℕ × ℕ) := [(3, 1), (9, 1), (0, 2), (132, 14)]

private theorem cone_12_1_generators_checked :
    ∀ g ∈ cone_12_1_generators, NewPairPartition g.2 12 g.1 (· = .star) := by
  intro g hg
  simp only [cone_12_1_generators, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact kernel_12_1_3_1
  · exact kernel_12_1_9_1
  · exact kernel_12_1_0_2
  · exact kernel_12_1_132_14

private def cone_12_1_plans0 : List (List ℕ) := []

private theorem cone_12_1_check0 :
    ∀ m : Fin 132, m.val % 2 = 0 % 2 →
      7 * m.val ≤ 66 * 0 →
      (7 * m.val) % 3 = (66 * 0) % 3 →
      KernelCombination cone_12_1_generators (cone_12_1_plans0.getD m.val []) m.val 0 := by
  decide +kernel

private def cone_12_1_plans1 : List (List ℕ) := [[], [], [], [0], [], [], [], [], [], [1]]

private theorem cone_12_1_check1 :
    ∀ m : Fin 132, m.val % 2 = 1 % 2 →
      7 * m.val ≤ 66 * 1 →
      (7 * m.val) % 3 = (66 * 1) % 3 →
      KernelCombination cone_12_1_generators (cone_12_1_plans1.getD m.val []) m.val 1 := by
  decide +kernel

private def cone_12_1_plans2 : List (List ℕ) := [[2], [], [], [], [], [], [0, 0], [], [], [], [], [], [0, 1], [], [], [],
  [], [], [1, 1]]

private theorem cone_12_1_check2 :
    ∀ m : Fin 132, m.val % 2 = 2 % 2 →
      7 * m.val ≤ 66 * 2 →
      (7 * m.val) % 3 = (66 * 2) % 3 →
      KernelCombination cone_12_1_generators (cone_12_1_plans2.getD m.val []) m.val 2 := by
  decide +kernel

private def cone_12_1_plans3 : List (List ℕ) := [[], [], [], [0, 2], [], [], [], [], [], [0, 0, 0], [], [], [], [], [], [0, 0, 1],
  [], [], [], [], [], [0, 1, 1], [], [], [], [], [], [1, 1, 1]]

private theorem cone_12_1_check3 :
    ∀ m : Fin 132, m.val % 2 = 3 % 2 →
      7 * m.val ≤ 66 * 3 →
      (7 * m.val) % 3 = (66 * 3) % 3 →
      KernelCombination cone_12_1_generators (cone_12_1_plans3.getD m.val []) m.val 3 := by
  decide +kernel

private def cone_12_1_plans4 : List (List ℕ) := [[2, 2], [], [], [], [], [], [0, 0, 2], [], [], [], [], [], [0, 0, 0, 0], [], [], [],
  [], [], [0, 0, 0, 1], [], [], [], [], [], [0, 0, 1, 1], [], [], [], [], [], [0, 1, 1, 1], [],
  [], [], [], [], [1, 1, 1, 1]]

private theorem cone_12_1_check4 :
    ∀ m : Fin 132, m.val % 2 = 4 % 2 →
      7 * m.val ≤ 66 * 4 →
      (7 * m.val) % 3 = (66 * 4) % 3 →
      KernelCombination cone_12_1_generators (cone_12_1_plans4.getD m.val []) m.val 4 := by
  decide +kernel

private def cone_12_1_plans5 : List (List ℕ) := [[], [], [], [0, 2, 2], [], [], [], [], [], [0, 0, 0, 2], [], [], [], [], [], [0, 0, 0, 0, 0],
  [], [], [], [], [], [0, 0, 0, 0, 1], [], [], [], [], [], [0, 0, 0, 1, 1], [], [], [], [],
  [], [0, 0, 1, 1, 1], [], [], [], [], [], [0, 1, 1, 1, 1], [], [], [], [], [], [1, 1, 1, 1, 1]]

private theorem cone_12_1_check5 :
    ∀ m : Fin 132, m.val % 2 = 5 % 2 →
      7 * m.val ≤ 66 * 5 →
      (7 * m.val) % 3 = (66 * 5) % 3 →
      KernelCombination cone_12_1_generators (cone_12_1_plans5.getD m.val []) m.val 5 := by
  decide +kernel

private def cone_12_1_plans6 : List (List ℕ) := [[2, 2, 2], [], [], [], [], [], [0, 0, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 2], [], [], [],
  [], [], [0, 0, 0, 0, 0, 0], [], [], [], [], [], [0, 0, 0, 0, 0, 1], [], [], [], [], [], [0, 0, 0, 0, 1, 1], [],
  [], [], [], [], [0, 0, 0, 1, 1, 1], [], [], [], [], [], [0, 0, 1, 1, 1, 1], [], [], [], [], [],
  [0, 1, 1, 1, 1, 1], [], [], [], [], [], [1, 1, 1, 1, 1, 1]]

private theorem cone_12_1_check6 :
    ∀ m : Fin 132, m.val % 2 = 6 % 2 →
      7 * m.val ≤ 66 * 6 →
      (7 * m.val) % 3 = (66 * 6) % 3 →
      KernelCombination cone_12_1_generators (cone_12_1_plans6.getD m.val []) m.val 6 := by
  decide +kernel

private def cone_12_1_plans7 : List (List ℕ) := [[], [], [], [0, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 2],
  [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 1], [], [], [], [],
  [], [0, 0, 0, 0, 0, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 1, 1, 1, 1], [], [],
  [], [], [], [0, 0, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [1, 1, 1, 1, 1, 1, 1]]

private theorem cone_12_1_check7 :
    ∀ m : Fin 132, m.val % 2 = 7 % 2 →
      7 * m.val ≤ 66 * 7 →
      (7 * m.val) % 3 = (66 * 7) % 3 →
      KernelCombination cone_12_1_generators (cone_12_1_plans7.getD m.val []) m.val 7 := by
  decide +kernel

private def cone_12_1_plans8 : List (List ℕ) := [[2, 2, 2, 2], [], [], [], [], [], [0, 0, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 2, 2], [], [], [],
  [], [], [0, 0, 0, 0, 0, 0, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 1], [],
  [], [], [], [], [0, 0, 0, 0, 0, 0, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 1, 1, 1], [], [], [], [], [],
  [0, 0, 0, 0, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 1, 1, 1, 1, 1, 1], [], [], [],
  [], [], [0, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [1, 1, 1, 1, 1, 1, 1, 1]]

private theorem cone_12_1_check8 :
    ∀ m : Fin 132, m.val % 2 = 8 % 2 →
      7 * m.val ≤ 66 * 8 →
      (7 * m.val) % 3 = (66 * 8) % 3 →
      KernelCombination cone_12_1_generators (cone_12_1_plans8.getD m.val []) m.val 8 := by
  decide +kernel

private def cone_12_1_plans9 : List (List ℕ) := [[], [], [], [0, 2, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 2, 2],
  [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [],
  [], [0, 0, 0, 0, 0, 0, 0, 0, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 1, 1, 1], [], [],
  [], [], [], [0, 0, 0, 0, 0, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 1, 1, 1, 1, 1, 1],
  [], [], [], [], [], [0, 0, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [],
  [], [1, 1, 1, 1, 1, 1, 1, 1, 1]]

private theorem cone_12_1_check9 :
    ∀ m : Fin 132, m.val % 2 = 9 % 2 →
      7 * m.val ≤ 66 * 9 →
      (7 * m.val) % 3 = (66 * 9) % 3 →
      KernelCombination cone_12_1_generators (cone_12_1_plans9.getD m.val []) m.val 9 := by
  decide +kernel

private def cone_12_1_plans10 : List (List ℕ) := [[2, 2, 2, 2, 2], [], [], [], [], [], [0, 0, 2, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 2, 2, 2], [], [], [],
  [], [], [0, 0, 0, 0, 0, 0, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [],
  [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [], [], [], [], [],
  [0, 0, 0, 0, 0, 0, 0, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 1, 1, 1, 1, 1], [], [], [],
  [], [], [0, 0, 0, 0, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 1, 1, 1, 1, 1, 1, 1, 1], [],
  [], [], [], [], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]

private theorem cone_12_1_check10 :
    ∀ m : Fin 132, m.val % 2 = 10 % 2 →
      7 * m.val ≤ 66 * 10 →
      (7 * m.val) % 3 = (66 * 10) % 3 →
      KernelCombination cone_12_1_generators (cone_12_1_plans10.getD m.val []) m.val 10 := by
  decide +kernel

private def cone_12_1_plans11 : List (List ℕ) := [[], [], [], [0, 2, 2, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 2, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 2, 2, 2],
  [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2], [], [], [], [],
  [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [], [],
  [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1],
  [], [], [], [], [], [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1], [], [], [], [],
  [], [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [],
  [], [], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]

private theorem cone_12_1_check11 :
    ∀ m : Fin 132, m.val % 2 = 11 % 2 →
      7 * m.val ≤ 66 * 11 →
      (7 * m.val) % 3 = (66 * 11) % 3 →
      KernelCombination cone_12_1_generators (cone_12_1_plans11.getD m.val []) m.val 11 := by
  decide +kernel

private def cone_12_1_plans12 : List (List ℕ) := [[2, 2, 2, 2, 2, 2], [], [], [], [], [], [0, 0, 2, 2, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 2, 2, 2, 2], [], [], [],
  [], [], [0, 0, 0, 0, 0, 0, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], [],
  [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], [], [], [], [],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [], [], [],
  [], [], [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1], [],
  [], [], [], [], [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [],
  [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]

private theorem cone_12_1_check12 :
    ∀ m : Fin 132, m.val % 2 = 12 % 2 →
      7 * m.val ≤ 66 * 12 →
      (7 * m.val) % 3 = (66 * 12) % 3 →
      KernelCombination cone_12_1_generators (cone_12_1_plans12.getD m.val []) m.val 12 := by
  decide +kernel

private def cone_12_1_plans13 : List (List ℕ) := [[], [], [], [0, 2, 2, 2, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 2, 2, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 2, 2, 2, 2],
  [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2], [], [], [], [],
  [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], [],
  [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
  [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1], [], [], [], [],
  [], [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [],
  [], [], [], [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [], [], [], [], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]

private theorem cone_12_1_check13 :
    ∀ m : Fin 132, m.val % 2 = 13 % 2 →
      7 * m.val ≤ 66 * 13 →
      (7 * m.val) % 3 = (66 * 13) % 3 →
      KernelCombination cone_12_1_generators (cone_12_1_plans13.getD m.val []) m.val 13 := by
  decide +kernel

private def cone_12_1_plans14 : List (List ℕ) := [[2, 2, 2, 2, 2, 2, 2], [], [], [], [], [], [0, 0, 2, 2, 2, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 2, 2, 2, 2, 2], [], [], [],
  [], [], [0, 0, 0, 0, 0, 0, 2, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2], [],
  [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1], [], [], [],
  [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1], [],
  [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [],
  [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [],
  [], [], [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]

private theorem cone_12_1_check14 :
    ∀ m : Fin 132, m.val % 2 = 14 % 2 →
      7 * m.val ≤ 66 * 14 →
      (7 * m.val) % 3 = (66 * 14) % 3 →
      KernelCombination cone_12_1_generators (cone_12_1_plans14.getD m.val []) m.val 14 := by
  decide +kernel

private def cone_12_1_plans15 : List (List ℕ) := [[], [], [], [0, 2, 2, 2, 2, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 2, 2, 2, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 2, 2, 2, 2, 2],
  [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2], [], [], [], [],
  [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [], [],
  [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1],
  [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1], [], [], [], [],
  [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1], [], [],
  [], [], [], [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [], [], [], [], [], [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [],
  [], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]

private theorem cone_12_1_check15 :
    ∀ m : Fin 132, m.val % 2 = 15 % 2 →
      7 * m.val ≤ 66 * 15 →
      (7 * m.val) % 3 = (66 * 15) % 3 →
      KernelCombination cone_12_1_generators (cone_12_1_plans15.getD m.val []) m.val 15 := by
  decide +kernel

theorem cone_12_1 (m k : ℕ) (hpar : m % 2 = k % 2)
    (hcost : 7 * m ≤ 66 * k)
    (hmod : (7 * m) % 3 = (66 * k) % 3) :
    NewPairPartition k 12 m (· = .star) := by
  refine newPairPartition_of_box (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) kernel_12_1_132_14
    kernel_12_1_0_2 ?_ m k hpar hcost hmod
  intro m k hm hk hp hb hmod
  let j : Fin 16 := ⟨k, hk⟩
  change m % 2 = j.val % 2 at hp
  change 7 * m ≤ 66 * j.val at hb
  change (7 * m) % 3 = (66 * j.val) % 3 at hmod
  change NewPairPartition j.val 12 m (· = .star)
  clear_value j
  fin_cases j
  · exact (cone_12_1_check0 ⟨m, hm⟩ hp hb hmod).partition cone_12_1_generators_checked
  · exact (cone_12_1_check1 ⟨m, hm⟩ hp hb hmod).partition cone_12_1_generators_checked
  · exact (cone_12_1_check2 ⟨m, hm⟩ hp hb hmod).partition cone_12_1_generators_checked
  · exact (cone_12_1_check3 ⟨m, hm⟩ hp hb hmod).partition cone_12_1_generators_checked
  · exact (cone_12_1_check4 ⟨m, hm⟩ hp hb hmod).partition cone_12_1_generators_checked
  · exact (cone_12_1_check5 ⟨m, hm⟩ hp hb hmod).partition cone_12_1_generators_checked
  · exact (cone_12_1_check6 ⟨m, hm⟩ hp hb hmod).partition cone_12_1_generators_checked
  · exact (cone_12_1_check7 ⟨m, hm⟩ hp hb hmod).partition cone_12_1_generators_checked
  · exact (cone_12_1_check8 ⟨m, hm⟩ hp hb hmod).partition cone_12_1_generators_checked
  · exact (cone_12_1_check9 ⟨m, hm⟩ hp hb hmod).partition cone_12_1_generators_checked
  · exact (cone_12_1_check10 ⟨m, hm⟩ hp hb hmod).partition cone_12_1_generators_checked
  · exact (cone_12_1_check11 ⟨m, hm⟩ hp hb hmod).partition cone_12_1_generators_checked
  · exact (cone_12_1_check12 ⟨m, hm⟩ hp hb hmod).partition cone_12_1_generators_checked
  · exact (cone_12_1_check13 ⟨m, hm⟩ hp hb hmod).partition cone_12_1_generators_checked
  · exact (cone_12_1_check14 ⟨m, hm⟩ hp hb hmod).partition cone_12_1_generators_checked
  · exact (cone_12_1_check15 ⟨m, hm⟩ hp hb hmod).partition cone_12_1_generators_checked

end SarvateZhang
