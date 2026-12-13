module

public import SarvateZhang.KernelLift
public import SarvateZhang.Kernels.Order12

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace SarvateZhang

-- Generated finite certificate data and their verification.
private def cone_12_2_generators : List (ℕ × ℕ) := [(3, 1), (0, 2), (12, 2), (21, 3), (30, 4), (39, 5), (48, 6), (57, 7), (66, 8)]

private theorem cone_12_2_generators_checked :
    ∀ g ∈ cone_12_2_generators, NewPairPartition g.2 12 g.1 (· = .doubleStar) := by
  intro g hg
  simp only [cone_12_2_generators, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact kernel_12_2_3_1
  · exact kernel_12_2_0_2
  · exact kernel_12_2_12_2
  · exact kernel_12_2_21_3
  · exact kernel_12_2_30_4
  · exact kernel_12_2_39_5
  · exact kernel_12_2_48_6
  · exact kernel_12_2_57_7
  · exact kernel_12_2_66_8

private def cone_12_2_plans0 : List (List ℕ) := []

private theorem cone_12_2_check0 :
    ∀ m : Fin 66, m.val % 2 = 0 % 2 →
      8 * m.val ≤ 66 * 0 →
      (8 * m.val) % 3 = (66 * 0) % 3 →
      KernelCombination cone_12_2_generators (cone_12_2_plans0.getD m.val []) m.val 0 := by
  decide +kernel

private def cone_12_2_plans1 : List (List ℕ) := [[], [], [], [0]]

private theorem cone_12_2_check1 :
    ∀ m : Fin 66, m.val % 2 = 1 % 2 →
      8 * m.val ≤ 66 * 1 →
      (8 * m.val) % 3 = (66 * 1) % 3 →
      KernelCombination cone_12_2_generators (cone_12_2_plans1.getD m.val []) m.val 1 := by
  decide +kernel

private def cone_12_2_plans2 : List (List ℕ) := [[1], [], [], [], [], [], [0, 0], [], [], [], [], [], [2]]

private theorem cone_12_2_check2 :
    ∀ m : Fin 66, m.val % 2 = 2 % 2 →
      8 * m.val ≤ 66 * 2 →
      (8 * m.val) % 3 = (66 * 2) % 3 →
      KernelCombination cone_12_2_generators (cone_12_2_plans2.getD m.val []) m.val 2 := by
  decide +kernel

private def cone_12_2_plans3 : List (List ℕ) := [[], [], [], [0, 1], [], [], [], [], [], [0, 0, 0], [], [], [], [], [], [0, 2],
  [], [], [], [], [], [3]]

private theorem cone_12_2_check3 :
    ∀ m : Fin 66, m.val % 2 = 3 % 2 →
      8 * m.val ≤ 66 * 3 →
      (8 * m.val) % 3 = (66 * 3) % 3 →
      KernelCombination cone_12_2_generators (cone_12_2_plans3.getD m.val []) m.val 3 := by
  decide +kernel

private def cone_12_2_plans4 : List (List ℕ) := [[1, 1], [], [], [], [], [], [0, 0, 1], [], [], [], [], [], [0, 0, 0, 0], [], [], [],
  [], [], [0, 0, 2], [], [], [], [], [], [0, 3], [], [], [], [], [], [4]]

private theorem cone_12_2_check4 :
    ∀ m : Fin 66, m.val % 2 = 4 % 2 →
      8 * m.val ≤ 66 * 4 →
      (8 * m.val) % 3 = (66 * 4) % 3 →
      KernelCombination cone_12_2_generators (cone_12_2_plans4.getD m.val []) m.val 4 := by
  decide +kernel

private def cone_12_2_plans5 : List (List ℕ) := [[], [], [], [0, 1, 1], [], [], [], [], [], [0, 0, 0, 1], [], [], [], [], [], [0, 0, 0, 0, 0],
  [], [], [], [], [], [0, 0, 0, 2], [], [], [], [], [], [0, 0, 3], [], [], [], [],
  [], [0, 4], [], [], [], [], [], [5]]

private theorem cone_12_2_check5 :
    ∀ m : Fin 66, m.val % 2 = 5 % 2 →
      8 * m.val ≤ 66 * 5 →
      (8 * m.val) % 3 = (66 * 5) % 3 →
      KernelCombination cone_12_2_generators (cone_12_2_plans5.getD m.val []) m.val 5 := by
  decide +kernel

private def cone_12_2_plans6 : List (List ℕ) := [[1, 1, 1], [], [], [], [], [], [0, 0, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 1], [], [], [],
  [], [], [0, 0, 0, 0, 0, 0], [], [], [], [], [], [0, 0, 0, 0, 2], [], [], [], [], [], [0, 0, 0, 3], [],
  [], [], [], [], [0, 0, 4], [], [], [], [], [], [0, 5], [], [], [], [], [],
  [6]]

private theorem cone_12_2_check6 :
    ∀ m : Fin 66, m.val % 2 = 6 % 2 →
      8 * m.val ≤ 66 * 6 →
      (8 * m.val) % 3 = (66 * 6) % 3 →
      KernelCombination cone_12_2_generators (cone_12_2_plans6.getD m.val []) m.val 6 := by
  decide +kernel

private def cone_12_2_plans7 : List (List ℕ) := [[], [], [], [0, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 1],
  [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0], [], [], [], [], [], [0, 0, 0, 0, 0, 2], [], [], [], [],
  [], [0, 0, 0, 0, 3], [], [], [], [], [], [0, 0, 0, 4], [], [], [], [], [], [0, 0, 5], [], [],
  [], [], [], [0, 6], [], [], [], [], [], [7]]

private theorem cone_12_2_check7 :
    ∀ m : Fin 66, m.val % 2 = 7 % 2 →
      8 * m.val ≤ 66 * 7 →
      (8 * m.val) % 3 = (66 * 7) % 3 →
      KernelCombination cone_12_2_generators (cone_12_2_plans7.getD m.val []) m.val 7 := by
  decide +kernel

private def cone_12_2_plans8 : List (List ℕ) := [[1, 1, 1, 1], [], [], [], [], [], [0, 0, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 1, 1], [], [], [],
  [], [], [0, 0, 0, 0, 0, 0, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 2], [],
  [], [], [], [], [0, 0, 0, 0, 0, 3], [], [], [], [], [], [0, 0, 0, 0, 4], [], [], [], [], [],
  [0, 0, 0, 5], [], [], [], [], [], [0, 0, 6], [], [], [], [], [], [0, 7]]

private theorem cone_12_2_check8 :
    ∀ m : Fin 66, m.val % 2 = 8 % 2 →
      8 * m.val ≤ 66 * 8 →
      (8 * m.val) % 3 = (66 * 8) % 3 →
      KernelCombination cone_12_2_generators (cone_12_2_plans8.getD m.val []) m.val 8 := by
  decide +kernel

private def cone_12_2_plans9 : List (List ℕ) := [[], [], [], [0, 1, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 1, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 1, 1],
  [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [],
  [], [0, 0, 0, 0, 0, 0, 0, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 3], [], [], [], [], [], [0, 0, 0, 0, 0, 4], [], [],
  [], [], [], [0, 0, 0, 0, 5], [], [], [], [], [], [0, 0, 0, 6], [], [], [], [], [], [0, 0, 7]]

private theorem cone_12_2_check9 :
    ∀ m : Fin 66, m.val % 2 = 9 % 2 →
      8 * m.val ≤ 66 * 9 →
      (8 * m.val) % 3 = (66 * 9) % 3 →
      KernelCombination cone_12_2_generators (cone_12_2_plans9.getD m.val []) m.val 9 := by
  decide +kernel

theorem cone_12_2 (m k : ℕ) (hpar : m % 2 = k % 2)
    (hcost : 8 * m ≤ 66 * k)
    (hmod : (8 * m) % 3 = (66 * k) % 3) :
    NewPairPartition k 12 m (· = .doubleStar) := by
  refine newPairPartition_of_box (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) kernel_12_2_66_8
    kernel_12_2_0_2 ?_ m k hpar hcost hmod
  intro m k hm hk hp hb hmod
  let j : Fin 10 := ⟨k, hk⟩
  change m % 2 = j.val % 2 at hp
  change 8 * m ≤ 66 * j.val at hb
  change (8 * m) % 3 = (66 * j.val) % 3 at hmod
  change NewPairPartition j.val 12 m (· = .doubleStar)
  clear_value j
  fin_cases j
  · exact (cone_12_2_check0 ⟨m, hm⟩ hp hb hmod).partition cone_12_2_generators_checked
  · exact (cone_12_2_check1 ⟨m, hm⟩ hp hb hmod).partition cone_12_2_generators_checked
  · exact (cone_12_2_check2 ⟨m, hm⟩ hp hb hmod).partition cone_12_2_generators_checked
  · exact (cone_12_2_check3 ⟨m, hm⟩ hp hb hmod).partition cone_12_2_generators_checked
  · exact (cone_12_2_check4 ⟨m, hm⟩ hp hb hmod).partition cone_12_2_generators_checked
  · exact (cone_12_2_check5 ⟨m, hm⟩ hp hb hmod).partition cone_12_2_generators_checked
  · exact (cone_12_2_check6 ⟨m, hm⟩ hp hb hmod).partition cone_12_2_generators_checked
  · exact (cone_12_2_check7 ⟨m, hm⟩ hp hb hmod).partition cone_12_2_generators_checked
  · exact (cone_12_2_check8 ⟨m, hm⟩ hp hb hmod).partition cone_12_2_generators_checked
  · exact (cone_12_2_check9 ⟨m, hm⟩ hp hb hmod).partition cone_12_2_generators_checked

end SarvateZhang
