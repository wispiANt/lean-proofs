module

public import SarvateZhang.KernelLift
public import SarvateZhang.Kernels.Order16

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace SarvateZhang

-- Generated finite certificate data and their verification.
private def cone_16_1_generators : List (ℕ × ℕ) := [(1, 1), (3, 1), (5, 1), (7, 1), (9, 1), (11, 1), (13, 1), (0, 2), (80, 6)]

private theorem cone_16_1_generators_checked :
    ∀ g ∈ cone_16_1_generators, NewPairPartition g.2 16 g.1 (· = .star) := by
  intro g hg
  simp only [cone_16_1_generators, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact kernel_16_1_1_1
  · exact kernel_16_1_3_1
  · exact kernel_16_1_5_1
  · exact kernel_16_1_7_1
  · exact kernel_16_1_9_1
  · exact kernel_16_1_11_1
  · exact kernel_16_1_13_1
  · exact kernel_16_1_0_2
  · exact kernel_16_1_80_6

private def cone_16_1_plans0 : List (List ℕ) := []

private theorem cone_16_1_check0 :
    ∀ m : Fin 80, m.val % 2 = 0 % 2 →
      9 * m.val ≤ 120 * 0 →
      (9 * m.val) % 3 = (120 * 0) % 3 →
      KernelCombination cone_16_1_generators (cone_16_1_plans0.getD m.val []) m.val 0 := by
  decide +kernel

private def cone_16_1_plans1 : List (List ℕ) := [[], [0], [], [1], [], [2], [], [3], [], [4], [], [5], [], [6]]

private theorem cone_16_1_check1 :
    ∀ m : Fin 80, m.val % 2 = 1 % 2 →
      9 * m.val ≤ 120 * 1 →
      (9 * m.val) % 3 = (120 * 1) % 3 →
      KernelCombination cone_16_1_generators (cone_16_1_plans1.getD m.val []) m.val 1 := by
  decide +kernel

private def cone_16_1_plans2 : List (List ℕ) := [[7], [], [0, 0], [], [0, 1], [], [0, 2], [], [0, 3], [], [0, 4], [], [0, 5], [], [0, 6], [],
  [1, 6], [], [2, 6], [], [3, 6], [], [4, 6], [], [5, 6], [], [6, 6]]

private theorem cone_16_1_check2 :
    ∀ m : Fin 80, m.val % 2 = 2 % 2 →
      9 * m.val ≤ 120 * 2 →
      (9 * m.val) % 3 = (120 * 2) % 3 →
      KernelCombination cone_16_1_generators (cone_16_1_plans2.getD m.val []) m.val 2 := by
  decide +kernel

private def cone_16_1_plans3 : List (List ℕ) := [[], [0, 7], [], [0, 0, 0], [], [0, 0, 1], [], [0, 0, 2], [], [0, 0, 3], [], [0, 0, 4], [], [0, 0, 5], [], [0, 0, 6],
  [], [0, 1, 6], [], [0, 2, 6], [], [0, 3, 6], [], [0, 4, 6], [], [0, 5, 6], [], [0, 6, 6], [], [1, 6, 6], [], [2, 6, 6],
  [], [3, 6, 6], [], [4, 6, 6], [], [5, 6, 6], [], [6, 6, 6]]

private theorem cone_16_1_check3 :
    ∀ m : Fin 80, m.val % 2 = 3 % 2 →
      9 * m.val ≤ 120 * 3 →
      (9 * m.val) % 3 = (120 * 3) % 3 →
      KernelCombination cone_16_1_generators (cone_16_1_plans3.getD m.val []) m.val 3 := by
  decide +kernel

private def cone_16_1_plans4 : List (List ℕ) := [[7, 7], [], [0, 0, 7], [], [0, 0, 0, 0], [], [0, 0, 0, 1], [], [0, 0, 0, 2], [], [0, 0, 0, 3], [], [0, 0, 0, 4], [], [0, 0, 0, 5], [],
  [0, 0, 0, 6], [], [0, 0, 1, 6], [], [0, 0, 2, 6], [], [0, 0, 3, 6], [], [0, 0, 4, 6], [], [0, 0, 5, 6], [], [0, 0, 6, 6], [], [0, 1, 6, 6], [],
  [0, 2, 6, 6], [], [0, 3, 6, 6], [], [0, 4, 6, 6], [], [0, 5, 6, 6], [], [0, 6, 6, 6], [], [1, 6, 6, 6], [], [2, 6, 6, 6], [], [3, 6, 6, 6], [],
  [4, 6, 6, 6], [], [5, 6, 6, 6], [], [6, 6, 6, 6]]

private theorem cone_16_1_check4 :
    ∀ m : Fin 80, m.val % 2 = 4 % 2 →
      9 * m.val ≤ 120 * 4 →
      (9 * m.val) % 3 = (120 * 4) % 3 →
      KernelCombination cone_16_1_generators (cone_16_1_plans4.getD m.val []) m.val 4 := by
  decide +kernel

private def cone_16_1_plans5 : List (List ℕ) := [[], [0, 7, 7], [], [0, 0, 0, 7], [], [0, 0, 0, 0, 0], [], [0, 0, 0, 0, 1], [], [0, 0, 0, 0, 2], [], [0, 0, 0, 0, 3], [], [0, 0, 0, 0, 4], [], [0, 0, 0, 0, 5],
  [], [0, 0, 0, 0, 6], [], [0, 0, 0, 1, 6], [], [0, 0, 0, 2, 6], [], [0, 0, 0, 3, 6], [], [0, 0, 0, 4, 6], [], [0, 0, 0, 5, 6], [], [0, 0, 0, 6, 6], [], [0, 0, 1, 6, 6],
  [], [0, 0, 2, 6, 6], [], [0, 0, 3, 6, 6], [], [0, 0, 4, 6, 6], [], [0, 0, 5, 6, 6], [], [0, 0, 6, 6, 6], [], [0, 1, 6, 6, 6], [], [0, 2, 6, 6, 6], [], [0, 3, 6, 6, 6],
  [], [0, 4, 6, 6, 6], [], [0, 5, 6, 6, 6], [], [0, 6, 6, 6, 6], [], [1, 6, 6, 6, 6], [], [2, 6, 6, 6, 6], [], [3, 6, 6, 6, 6], [], [4, 6, 6, 6, 6], [], [5, 6, 6, 6, 6],
  [], [6, 6, 6, 6, 6]]

private theorem cone_16_1_check5 :
    ∀ m : Fin 80, m.val % 2 = 5 % 2 →
      9 * m.val ≤ 120 * 5 →
      (9 * m.val) % 3 = (120 * 5) % 3 →
      KernelCombination cone_16_1_generators (cone_16_1_plans5.getD m.val []) m.val 5 := by
  decide +kernel

private def cone_16_1_plans6 : List (List ℕ) := [[7, 7, 7], [], [0, 0, 7, 7], [], [0, 0, 0, 0, 7], [], [0, 0, 0, 0, 0, 0], [], [0, 0, 0, 0, 0, 1], [], [0, 0, 0, 0, 0, 2], [], [0, 0, 0, 0, 0, 3], [], [0, 0, 0, 0, 0, 4], [],
  [0, 0, 0, 0, 0, 5], [], [0, 0, 0, 0, 0, 6], [], [0, 0, 0, 0, 1, 6], [], [0, 0, 0, 0, 2, 6], [], [0, 0, 0, 0, 3, 6], [], [0, 0, 0, 0, 4, 6], [], [0, 0, 0, 0, 5, 6], [], [0, 0, 0, 0, 6, 6], [],
  [0, 0, 0, 1, 6, 6], [], [0, 0, 0, 2, 6, 6], [], [0, 0, 0, 3, 6, 6], [], [0, 0, 0, 4, 6, 6], [], [0, 0, 0, 5, 6, 6], [], [0, 0, 0, 6, 6, 6], [], [0, 0, 1, 6, 6, 6], [], [0, 0, 2, 6, 6, 6], [],
  [0, 0, 3, 6, 6, 6], [], [0, 0, 4, 6, 6, 6], [], [0, 0, 5, 6, 6, 6], [], [0, 0, 6, 6, 6, 6], [], [0, 1, 6, 6, 6, 6], [], [0, 2, 6, 6, 6, 6], [], [0, 3, 6, 6, 6, 6], [], [0, 4, 6, 6, 6, 6], [],
  [0, 5, 6, 6, 6, 6], [], [0, 6, 6, 6, 6, 6], [], [1, 6, 6, 6, 6, 6], [], [2, 6, 6, 6, 6, 6], [], [3, 6, 6, 6, 6, 6], [], [4, 6, 6, 6, 6, 6], [], [5, 6, 6, 6, 6, 6], [], [6, 6, 6, 6, 6, 6]]

private theorem cone_16_1_check6 :
    ∀ m : Fin 80, m.val % 2 = 6 % 2 →
      9 * m.val ≤ 120 * 6 →
      (9 * m.val) % 3 = (120 * 6) % 3 →
      KernelCombination cone_16_1_generators (cone_16_1_plans6.getD m.val []) m.val 6 := by
  decide +kernel

private def cone_16_1_plans7 : List (List ℕ) := [[], [0, 7, 7, 7], [], [0, 0, 0, 7, 7], [], [0, 0, 0, 0, 0, 7], [], [0, 0, 0, 0, 0, 0, 0], [], [0, 0, 0, 0, 0, 0, 1], [], [0, 0, 0, 0, 0, 0, 2], [], [0, 0, 0, 0, 0, 0, 3], [], [0, 0, 0, 0, 0, 0, 4],
  [], [0, 0, 0, 0, 0, 0, 5], [], [0, 0, 0, 0, 0, 0, 6], [], [0, 0, 0, 0, 0, 1, 6], [], [0, 0, 0, 0, 0, 2, 6], [], [0, 0, 0, 0, 0, 3, 6], [], [0, 0, 0, 0, 0, 4, 6], [], [0, 0, 0, 0, 0, 5, 6], [], [0, 0, 0, 0, 0, 6, 6],
  [], [0, 0, 0, 0, 1, 6, 6], [], [0, 0, 0, 0, 2, 6, 6], [], [0, 0, 0, 0, 3, 6, 6], [], [0, 0, 0, 0, 4, 6, 6], [], [0, 0, 0, 0, 5, 6, 6], [], [0, 0, 0, 0, 6, 6, 6], [], [0, 0, 0, 1, 6, 6, 6], [], [0, 0, 0, 2, 6, 6, 6],
  [], [0, 0, 0, 3, 6, 6, 6], [], [0, 0, 0, 4, 6, 6, 6], [], [0, 0, 0, 5, 6, 6, 6], [], [0, 0, 0, 6, 6, 6, 6], [], [0, 0, 1, 6, 6, 6, 6], [], [0, 0, 2, 6, 6, 6, 6], [], [0, 0, 3, 6, 6, 6, 6], [], [0, 0, 4, 6, 6, 6, 6],
  [], [0, 0, 5, 6, 6, 6, 6], [], [0, 0, 6, 6, 6, 6, 6], [], [0, 1, 6, 6, 6, 6, 6], [], [0, 2, 6, 6, 6, 6, 6], [], [0, 3, 6, 6, 6, 6, 6], [], [0, 4, 6, 6, 6, 6, 6], [], [0, 5, 6, 6, 6, 6, 6], [], [0, 6, 6, 6, 6, 6, 6]]

private theorem cone_16_1_check7 :
    ∀ m : Fin 80, m.val % 2 = 7 % 2 →
      9 * m.val ≤ 120 * 7 →
      (9 * m.val) % 3 = (120 * 7) % 3 →
      KernelCombination cone_16_1_generators (cone_16_1_plans7.getD m.val []) m.val 7 := by
  decide +kernel

theorem cone_16_1 (m k : ℕ) (hpar : m % 2 = k % 2)
    (hcost : 9 * m ≤ 120 * k)
    (hmod : (9 * m) % 3 = (120 * k) % 3) :
    NewPairPartition k 16 m (· = .star) := by
  refine newPairPartition_of_box (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) kernel_16_1_80_6
    kernel_16_1_0_2 ?_ m k hpar hcost hmod
  intro m k hm hk hp hb hmod
  let j : Fin 8 := ⟨k, hk⟩
  change m % 2 = j.val % 2 at hp
  change 9 * m ≤ 120 * j.val at hb
  change (9 * m) % 3 = (120 * j.val) % 3 at hmod
  change NewPairPartition j.val 16 m (· = .star)
  clear_value j
  fin_cases j
  · exact (cone_16_1_check0 ⟨m, hm⟩ hp hb hmod).partition cone_16_1_generators_checked
  · exact (cone_16_1_check1 ⟨m, hm⟩ hp hb hmod).partition cone_16_1_generators_checked
  · exact (cone_16_1_check2 ⟨m, hm⟩ hp hb hmod).partition cone_16_1_generators_checked
  · exact (cone_16_1_check3 ⟨m, hm⟩ hp hb hmod).partition cone_16_1_generators_checked
  · exact (cone_16_1_check4 ⟨m, hm⟩ hp hb hmod).partition cone_16_1_generators_checked
  · exact (cone_16_1_check5 ⟨m, hm⟩ hp hb hmod).partition cone_16_1_generators_checked
  · exact (cone_16_1_check6 ⟨m, hm⟩ hp hb hmod).partition cone_16_1_generators_checked
  · exact (cone_16_1_check7 ⟨m, hm⟩ hp hb hmod).partition cone_16_1_generators_checked

end SarvateZhang
