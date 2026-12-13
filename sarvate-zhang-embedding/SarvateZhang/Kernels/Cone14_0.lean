module

public import SarvateZhang.KernelLift
public import SarvateZhang.Kernels.Order14

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace SarvateZhang

-- Generated finite certificate data and their verification.
private def cone_14_0_generators : List (ℕ × ℕ) := [(1, 1), (7, 1), (13, 1), (0, 6)]

private theorem cone_14_0_generators_checked :
    ∀ g ∈ cone_14_0_generators, NewPairPartition g.2 14 g.1 (· = .matching) := by
  intro g hg
  simp only [cone_14_0_generators, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact kernel_14_0_1_1
  · exact kernel_14_0_7_1
  · exact kernel_14_0_13_1
  · exact kernel_14_0_0_6

private def cone_14_0_plans0 : List (List ℕ) := []

private theorem cone_14_0_check0 :
    ∀ m : Fin 13, m.val % 2 = 0 % 2 →
      7 * m.val ≤ 91 * 0 →
      (7 * m.val) % 3 = (91 * 0) % 3 →
      KernelCombination cone_14_0_generators (cone_14_0_plans0.getD m.val []) m.val 0 := by
  decide +kernel

private def cone_14_0_plans1 : List (List ℕ) := [[], [0], [], [], [], [], [], [1]]

private theorem cone_14_0_check1 :
    ∀ m : Fin 13, m.val % 2 = 1 % 2 →
      7 * m.val ≤ 91 * 1 →
      (7 * m.val) % 3 = (91 * 1) % 3 →
      KernelCombination cone_14_0_generators (cone_14_0_plans1.getD m.val []) m.val 1 := by
  decide +kernel

private def cone_14_0_plans2 : List (List ℕ) := [[], [], [0, 0], [], [], [], [], [], [0, 1]]

private theorem cone_14_0_check2 :
    ∀ m : Fin 13, m.val % 2 = 2 % 2 →
      7 * m.val ≤ 91 * 2 →
      (7 * m.val) % 3 = (91 * 2) % 3 →
      KernelCombination cone_14_0_generators (cone_14_0_plans2.getD m.val []) m.val 2 := by
  decide +kernel

private def cone_14_0_plans3 : List (List ℕ) := [[], [], [], [0, 0, 0], [], [], [], [], [], [0, 0, 1]]

private theorem cone_14_0_check3 :
    ∀ m : Fin 13, m.val % 2 = 3 % 2 →
      7 * m.val ≤ 91 * 3 →
      (7 * m.val) % 3 = (91 * 3) % 3 →
      KernelCombination cone_14_0_generators (cone_14_0_plans3.getD m.val []) m.val 3 := by
  decide +kernel

private def cone_14_0_plans4 : List (List ℕ) := [[], [], [], [], [0, 0, 0, 0], [], [], [], [], [], [0, 0, 0, 1]]

private theorem cone_14_0_check4 :
    ∀ m : Fin 13, m.val % 2 = 4 % 2 →
      7 * m.val ≤ 91 * 4 →
      (7 * m.val) % 3 = (91 * 4) % 3 →
      KernelCombination cone_14_0_generators (cone_14_0_plans4.getD m.val []) m.val 4 := by
  decide +kernel

private def cone_14_0_plans5 : List (List ℕ) := [[], [], [], [], [], [0, 0, 0, 0, 0], [], [], [], [], [], [0, 0, 0, 0, 1]]

private theorem cone_14_0_check5 :
    ∀ m : Fin 13, m.val % 2 = 5 % 2 →
      7 * m.val ≤ 91 * 5 →
      (7 * m.val) % 3 = (91 * 5) % 3 →
      KernelCombination cone_14_0_generators (cone_14_0_plans5.getD m.val []) m.val 5 := by
  decide +kernel

private def cone_14_0_plans6 : List (List ℕ) := [[3], [], [], [], [], [], [0, 0, 0, 0, 0, 0], [], [], [], [], [], [0, 0, 0, 0, 0, 1]]

private theorem cone_14_0_check6 :
    ∀ m : Fin 13, m.val % 2 = 6 % 2 →
      7 * m.val ≤ 91 * 6 →
      (7 * m.val) % 3 = (91 * 6) % 3 →
      KernelCombination cone_14_0_generators (cone_14_0_plans6.getD m.val []) m.val 6 := by
  decide +kernel

theorem cone_14_0 (m k : ℕ) (hpar : m % 2 = k % 2)
    (hcost : 7 * m ≤ 91 * k)
    (hmod : (7 * m) % 3 = (91 * k) % 3) :
    NewPairPartition k 14 m (· = .matching) := by
  refine newPairPartition_of_box (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) kernel_14_0_13_1
    kernel_14_0_0_6 ?_ m k hpar hcost hmod
  intro m k hm hk hp hb hmod
  let j : Fin 7 := ⟨k, hk⟩
  change m % 2 = j.val % 2 at hp
  change 7 * m ≤ 91 * j.val at hb
  change (7 * m) % 3 = (91 * j.val) % 3 at hmod
  change NewPairPartition j.val 14 m (· = .matching)
  clear_value j
  fin_cases j
  · exact (cone_14_0_check0 ⟨m, hm⟩ hp hb hmod).partition cone_14_0_generators_checked
  · exact (cone_14_0_check1 ⟨m, hm⟩ hp hb hmod).partition cone_14_0_generators_checked
  · exact (cone_14_0_check2 ⟨m, hm⟩ hp hb hmod).partition cone_14_0_generators_checked
  · exact (cone_14_0_check3 ⟨m, hm⟩ hp hb hmod).partition cone_14_0_generators_checked
  · exact (cone_14_0_check4 ⟨m, hm⟩ hp hb hmod).partition cone_14_0_generators_checked
  · exact (cone_14_0_check5 ⟨m, hm⟩ hp hb hmod).partition cone_14_0_generators_checked
  · exact (cone_14_0_check6 ⟨m, hm⟩ hp hb hmod).partition cone_14_0_generators_checked

end SarvateZhang
