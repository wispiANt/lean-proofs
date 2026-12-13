module

public import SarvateZhang.KernelLift
public import SarvateZhang.Kernels.Order10

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace SarvateZhang

-- Generated finite certificate data and their verification.
private def cone_10_1_generators : List (ℕ × ℕ) := [(1, 1), (3, 1), (5, 1), (7, 1), (30, 4), (0, 2)]

private theorem cone_10_1_generators_checked :
    ∀ g ∈ cone_10_1_generators, NewPairPartition g.2 10 g.1 (· = .star) := by
  intro g hg
  simp only [cone_10_1_generators, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · exact kernel_10_1_1_1
  · exact kernel_10_1_3_1
  · exact kernel_10_1_5_1
  · exact kernel_10_1_7_1
  · exact kernel_10_1_30_4
  · exact kernel_10_1_0_2

private def cone_10_1_plans0 : List (List ℕ) := []

private theorem cone_10_1_check0 :
    ∀ m : Fin 30, m.val % 2 = 0 % 2 →
      6 * m.val ≤ 45 * 0 →
      (6 * m.val) % 3 = (45 * 0) % 3 →
      KernelCombination cone_10_1_generators (cone_10_1_plans0.getD m.val []) m.val 0 := by
  decide +kernel

private def cone_10_1_plans1 : List (List ℕ) := [[], [0], [], [1], [], [2], [], [3]]

private theorem cone_10_1_check1 :
    ∀ m : Fin 30, m.val % 2 = 1 % 2 →
      6 * m.val ≤ 45 * 1 →
      (6 * m.val) % 3 = (45 * 1) % 3 →
      KernelCombination cone_10_1_generators (cone_10_1_plans1.getD m.val []) m.val 1 := by
  decide +kernel

private def cone_10_1_plans2 : List (List ℕ) := [[5], [], [0, 0], [], [0, 1], [], [0, 2], [], [0, 3], [], [1, 3], [], [2, 3], [], [3, 3]]

private theorem cone_10_1_check2 :
    ∀ m : Fin 30, m.val % 2 = 2 % 2 →
      6 * m.val ≤ 45 * 2 →
      (6 * m.val) % 3 = (45 * 2) % 3 →
      KernelCombination cone_10_1_generators (cone_10_1_plans2.getD m.val []) m.val 2 := by
  decide +kernel

private def cone_10_1_plans3 : List (List ℕ) := [[], [0, 5], [], [0, 0, 0], [], [0, 0, 1], [], [0, 0, 2], [], [0, 0, 3], [], [0, 1, 3], [], [0, 2, 3], [], [0, 3, 3],
  [], [1, 3, 3], [], [2, 3, 3], [], [3, 3, 3]]

private theorem cone_10_1_check3 :
    ∀ m : Fin 30, m.val % 2 = 3 % 2 →
      6 * m.val ≤ 45 * 3 →
      (6 * m.val) % 3 = (45 * 3) % 3 →
      KernelCombination cone_10_1_generators (cone_10_1_plans3.getD m.val []) m.val 3 := by
  decide +kernel

private def cone_10_1_plans4 : List (List ℕ) := [[5, 5], [], [0, 0, 5], [], [0, 0, 0, 0], [], [0, 0, 0, 1], [], [0, 0, 0, 2], [], [0, 0, 0, 3], [], [0, 0, 1, 3], [], [0, 0, 2, 3], [],
  [0, 0, 3, 3], [], [0, 1, 3, 3], [], [0, 2, 3, 3], [], [0, 3, 3, 3], [], [1, 3, 3, 3], [], [2, 3, 3, 3], [], [3, 3, 3, 3]]

private theorem cone_10_1_check4 :
    ∀ m : Fin 30, m.val % 2 = 4 % 2 →
      6 * m.val ≤ 45 * 4 →
      (6 * m.val) % 3 = (45 * 4) % 3 →
      KernelCombination cone_10_1_generators (cone_10_1_plans4.getD m.val []) m.val 4 := by
  decide +kernel

private def cone_10_1_plans5 : List (List ℕ) := [[], [0, 5, 5], [], [0, 0, 0, 5], [], [0, 0, 0, 0, 0], [], [0, 0, 0, 0, 1], [], [0, 0, 0, 0, 2], [], [0, 0, 0, 0, 3], [], [0, 0, 0, 1, 3], [], [0, 0, 0, 2, 3],
  [], [0, 0, 0, 3, 3], [], [0, 0, 1, 3, 3], [], [0, 0, 2, 3, 3], [], [0, 0, 3, 3, 3], [], [0, 1, 3, 3, 3], [], [0, 2, 3, 3, 3], [], [0, 3, 3, 3, 3]]

private theorem cone_10_1_check5 :
    ∀ m : Fin 30, m.val % 2 = 5 % 2 →
      6 * m.val ≤ 45 * 5 →
      (6 * m.val) % 3 = (45 * 5) % 3 →
      KernelCombination cone_10_1_generators (cone_10_1_plans5.getD m.val []) m.val 5 := by
  decide +kernel

theorem cone_10_1 (m k : ℕ) (hpar : m % 2 = k % 2)
    (hcost : 6 * m ≤ 45 * k)
    (hmod : (6 * m) % 3 = (45 * k) % 3) :
    NewPairPartition k 10 m (· = .star) := by
  refine newPairPartition_of_box (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) kernel_10_1_30_4
    kernel_10_1_0_2 ?_ m k hpar hcost hmod
  intro m k hm hk hp hb hmod
  let j : Fin 6 := ⟨k, hk⟩
  change m % 2 = j.val % 2 at hp
  change 6 * m ≤ 45 * j.val at hb
  change (6 * m) % 3 = (45 * j.val) % 3 at hmod
  change NewPairPartition j.val 10 m (· = .star)
  clear_value j
  fin_cases j
  · exact (cone_10_1_check0 ⟨m, hm⟩ hp hb hmod).partition cone_10_1_generators_checked
  · exact (cone_10_1_check1 ⟨m, hm⟩ hp hb hmod).partition cone_10_1_generators_checked
  · exact (cone_10_1_check2 ⟨m, hm⟩ hp hb hmod).partition cone_10_1_generators_checked
  · exact (cone_10_1_check3 ⟨m, hm⟩ hp hb hmod).partition cone_10_1_generators_checked
  · exact (cone_10_1_check4 ⟨m, hm⟩ hp hb hmod).partition cone_10_1_generators_checked
  · exact (cone_10_1_check5 ⟨m, hm⟩ hp hb hmod).partition cone_10_1_generators_checked

end SarvateZhang
