module

public import SarvateZhang.KernelLift
public import SarvateZhang.Kernels.Order18

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace SarvateZhang

-- Generated finite certificate data and their verification.
private def cone_18_2_generators : List (ℕ × ℕ) := [(3, 1), (9, 1), (0, 2), (24, 2), (39, 3), (54, 4), (69, 5), (153, 11)]

private theorem cone_18_2_generators_checked :
    ∀ g ∈ cone_18_2_generators, NewPairPartition g.2 18 g.1 (· = .doubleStar) := by
  intro g hg
  simp only [cone_18_2_generators, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact kernel_18_2_3_1
  · exact kernel_18_2_9_1
  · exact kernel_18_2_0_2
  · exact kernel_18_2_24_2
  · exact kernel_18_2_39_3
  · exact kernel_18_2_54_4
  · exact kernel_18_2_69_5
  · exact kernel_18_2_153_11

private def cone_18_2_plans0 : List (List ℕ) := []

private theorem cone_18_2_check0 :
    ∀ m : Fin 153, m.val % 2 = 0 % 2 →
      11 * m.val ≤ 153 * 0 →
      (11 * m.val) % 3 = (153 * 0) % 3 →
      KernelCombination cone_18_2_generators (cone_18_2_plans0.getD m.val []) m.val 0 := by
  decide +kernel

private def cone_18_2_plans1 : List (List ℕ) := [[], [], [], [0], [], [], [], [], [], [1]]

private theorem cone_18_2_check1 :
    ∀ m : Fin 153, m.val % 2 = 1 % 2 →
      11 * m.val ≤ 153 * 1 →
      (11 * m.val) % 3 = (153 * 1) % 3 →
      KernelCombination cone_18_2_generators (cone_18_2_plans1.getD m.val []) m.val 1 := by
  decide +kernel

private def cone_18_2_plans2 : List (List ℕ) := [[2], [], [], [], [], [], [0, 0], [], [], [], [], [], [0, 1], [], [], [],
  [], [], [1, 1], [], [], [], [], [], [3]]

private theorem cone_18_2_check2 :
    ∀ m : Fin 153, m.val % 2 = 2 % 2 →
      11 * m.val ≤ 153 * 2 →
      (11 * m.val) % 3 = (153 * 2) % 3 →
      KernelCombination cone_18_2_generators (cone_18_2_plans2.getD m.val []) m.val 2 := by
  decide +kernel

private def cone_18_2_plans3 : List (List ℕ) := [[], [], [], [0, 2], [], [], [], [], [], [0, 0, 0], [], [], [], [], [], [0, 0, 1],
  [], [], [], [], [], [0, 1, 1], [], [], [], [], [], [0, 3], [], [], [], [],
  [], [1, 3], [], [], [], [], [], [4]]

private theorem cone_18_2_check3 :
    ∀ m : Fin 153, m.val % 2 = 3 % 2 →
      11 * m.val ≤ 153 * 3 →
      (11 * m.val) % 3 = (153 * 3) % 3 →
      KernelCombination cone_18_2_generators (cone_18_2_plans3.getD m.val []) m.val 3 := by
  decide +kernel

private def cone_18_2_plans4 : List (List ℕ) := [[2, 2], [], [], [], [], [], [0, 0, 2], [], [], [], [], [], [0, 0, 0, 0], [], [], [],
  [], [], [0, 0, 0, 1], [], [], [], [], [], [0, 0, 1, 1], [], [], [], [], [], [0, 0, 3], [],
  [], [], [], [], [0, 1, 3], [], [], [], [], [], [0, 4], [], [], [], [], [],
  [1, 4], [], [], [], [], [], [5]]

private theorem cone_18_2_check4 :
    ∀ m : Fin 153, m.val % 2 = 4 % 2 →
      11 * m.val ≤ 153 * 4 →
      (11 * m.val) % 3 = (153 * 4) % 3 →
      KernelCombination cone_18_2_generators (cone_18_2_plans4.getD m.val []) m.val 4 := by
  decide +kernel

private def cone_18_2_plans5 : List (List ℕ) := [[], [], [], [0, 2, 2], [], [], [], [], [], [0, 0, 0, 2], [], [], [], [], [], [0, 0, 0, 0, 0],
  [], [], [], [], [], [0, 0, 0, 0, 1], [], [], [], [], [], [0, 0, 0, 1, 1], [], [], [], [],
  [], [0, 0, 0, 3], [], [], [], [], [], [0, 0, 1, 3], [], [], [], [], [], [0, 0, 4], [], [],
  [], [], [], [0, 1, 4], [], [], [], [], [], [0, 5], [], [], [], [], [], [1, 5],
  [], [], [], [], [], [6]]

private theorem cone_18_2_check5 :
    ∀ m : Fin 153, m.val % 2 = 5 % 2 →
      11 * m.val ≤ 153 * 5 →
      (11 * m.val) % 3 = (153 * 5) % 3 →
      KernelCombination cone_18_2_generators (cone_18_2_plans5.getD m.val []) m.val 5 := by
  decide +kernel

private def cone_18_2_plans6 : List (List ℕ) := [[2, 2, 2], [], [], [], [], [], [0, 0, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 2], [], [], [],
  [], [], [0, 0, 0, 0, 0, 0], [], [], [], [], [], [0, 0, 0, 0, 0, 1], [], [], [], [], [], [0, 0, 0, 0, 1, 1], [],
  [], [], [], [], [0, 0, 0, 0, 3], [], [], [], [], [], [0, 0, 0, 1, 3], [], [], [], [], [],
  [0, 0, 0, 4], [], [], [], [], [], [0, 0, 1, 4], [], [], [], [], [], [0, 0, 5], [], [], [],
  [], [], [0, 1, 5], [], [], [], [], [], [0, 6], [], [], [], [], [], [1, 6]]

private theorem cone_18_2_check6 :
    ∀ m : Fin 153, m.val % 2 = 6 % 2 →
      11 * m.val ≤ 153 * 6 →
      (11 * m.val) % 3 = (153 * 6) % 3 →
      KernelCombination cone_18_2_generators (cone_18_2_plans6.getD m.val []) m.val 6 := by
  decide +kernel

private def cone_18_2_plans7 : List (List ℕ) := [[], [], [], [0, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 2],
  [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 1], [], [], [], [],
  [], [0, 0, 0, 0, 0, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 3], [], [], [], [], [], [0, 0, 0, 0, 1, 3], [], [],
  [], [], [], [0, 0, 0, 0, 4], [], [], [], [], [], [0, 0, 0, 1, 4], [], [], [], [], [], [0, 0, 0, 5],
  [], [], [], [], [], [0, 0, 1, 5], [], [], [], [], [], [0, 0, 6], [], [], [], [],
  [], [0, 1, 6], [], [], [], [], [], [1, 1, 6], [], [], [], [], [], [3, 6]]

private theorem cone_18_2_check7 :
    ∀ m : Fin 153, m.val % 2 = 7 % 2 →
      11 * m.val ≤ 153 * 7 →
      (11 * m.val) % 3 = (153 * 7) % 3 →
      KernelCombination cone_18_2_generators (cone_18_2_plans7.getD m.val []) m.val 7 := by
  decide +kernel

private def cone_18_2_plans8 : List (List ℕ) := [[2, 2, 2, 2], [], [], [], [], [], [0, 0, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 2, 2], [], [], [],
  [], [], [0, 0, 0, 0, 0, 0, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 1], [],
  [], [], [], [], [0, 0, 0, 0, 0, 0, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 3], [], [], [], [], [],
  [0, 0, 0, 0, 0, 1, 3], [], [], [], [], [], [0, 0, 0, 0, 0, 4], [], [], [], [], [], [0, 0, 0, 0, 1, 4], [], [], [],
  [], [], [0, 0, 0, 0, 5], [], [], [], [], [], [0, 0, 0, 1, 5], [], [], [], [], [], [0, 0, 0, 6], [],
  [], [], [], [], [0, 0, 1, 6], [], [], [], [], [], [0, 1, 1, 6], [], [], [], [], [],
  [0, 3, 6], [], [], [], [], [], [1, 3, 6], [], [], [], [], [], [4, 6]]

private theorem cone_18_2_check8 :
    ∀ m : Fin 153, m.val % 2 = 8 % 2 →
      11 * m.val ≤ 153 * 8 →
      (11 * m.val) % 3 = (153 * 8) % 3 →
      KernelCombination cone_18_2_generators (cone_18_2_plans8.getD m.val []) m.val 8 := by
  decide +kernel

private def cone_18_2_plans9 : List (List ℕ) := [[], [], [], [0, 2, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 2, 2],
  [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [],
  [], [0, 0, 0, 0, 0, 0, 0, 0, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 3], [], [],
  [], [], [], [0, 0, 0, 0, 0, 0, 1, 3], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 4], [], [], [], [], [], [0, 0, 0, 0, 0, 1, 4],
  [], [], [], [], [], [0, 0, 0, 0, 0, 5], [], [], [], [], [], [0, 0, 0, 0, 1, 5], [], [], [], [],
  [], [0, 0, 0, 0, 6], [], [], [], [], [], [0, 0, 0, 1, 6], [], [], [], [], [], [0, 0, 1, 1, 6], [], [],
  [], [], [], [0, 0, 3, 6], [], [], [], [], [], [0, 1, 3, 6], [], [], [], [], [], [0, 4, 6],
  [], [], [], [], [], [1, 4, 6], [], [], [], [], [], [5, 6]]

private theorem cone_18_2_check9 :
    ∀ m : Fin 153, m.val % 2 = 9 % 2 →
      11 * m.val ≤ 153 * 9 →
      (11 * m.val) % 3 = (153 * 9) % 3 →
      KernelCombination cone_18_2_generators (cone_18_2_plans9.getD m.val []) m.val 9 := by
  decide +kernel

private def cone_18_2_plans10 : List (List ℕ) := [[2, 2, 2, 2, 2], [], [], [], [], [], [0, 0, 2, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 2, 2, 2], [], [], [],
  [], [], [0, 0, 0, 0, 0, 0, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [],
  [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [], [], [], [], [],
  [0, 0, 0, 0, 0, 0, 0, 0, 3], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 1, 3], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 4], [], [], [],
  [], [], [0, 0, 0, 0, 0, 0, 1, 4], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 5], [], [], [], [], [], [0, 0, 0, 0, 0, 1, 5], [],
  [], [], [], [], [0, 0, 0, 0, 0, 6], [], [], [], [], [], [0, 0, 0, 0, 1, 6], [], [], [], [], [],
  [0, 0, 0, 1, 1, 6], [], [], [], [], [], [0, 0, 0, 3, 6], [], [], [], [], [], [0, 0, 1, 3, 6], [], [], [],
  [], [], [0, 0, 4, 6], [], [], [], [], [], [0, 1, 4, 6], [], [], [], [], [], [0, 5, 6], [],
  [], [], [], [], [1, 5, 6], [], [], [], [], [], [6, 6]]

private theorem cone_18_2_check10 :
    ∀ m : Fin 153, m.val % 2 = 10 % 2 →
      11 * m.val ≤ 153 * 10 →
      (11 * m.val) % 3 = (153 * 10) % 3 →
      KernelCombination cone_18_2_generators (cone_18_2_plans10.getD m.val []) m.val 10 := by
  decide +kernel

private def cone_18_2_plans11 : List (List ℕ) := [[], [], [], [0, 2, 2, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 2, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 2, 2, 2],
  [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2], [], [], [], [],
  [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [], [],
  [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 3], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 1, 3], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 4],
  [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 1, 4], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 5], [], [], [], [],
  [], [0, 0, 0, 0, 0, 0, 1, 5], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 6], [], [], [], [], [], [0, 0, 0, 0, 0, 1, 6], [], [],
  [], [], [], [0, 0, 0, 0, 1, 1, 6], [], [], [], [], [], [0, 0, 0, 0, 3, 6], [], [], [], [], [], [0, 0, 0, 1, 3, 6],
  [], [], [], [], [], [0, 0, 0, 4, 6], [], [], [], [], [], [0, 0, 1, 4, 6], [], [], [], [],
  [], [0, 0, 5, 6], [], [], [], [], [], [0, 1, 5, 6], [], [], [], [], [], [0, 6, 6], [], [],
  [], [], [], [1, 6, 6]]

private theorem cone_18_2_check11 :
    ∀ m : Fin 153, m.val % 2 = 11 % 2 →
      11 * m.val ≤ 153 * 11 →
      (11 * m.val) % 3 = (153 * 11) % 3 →
      KernelCombination cone_18_2_generators (cone_18_2_plans11.getD m.val []) m.val 11 := by
  decide +kernel

private def cone_18_2_plans12 : List (List ℕ) := [[2, 2, 2, 2, 2, 2], [], [], [], [], [], [0, 0, 2, 2, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 2, 2, 2, 2], [], [], [],
  [], [], [0, 0, 0, 0, 0, 0, 2, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 2, 2], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], [],
  [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [], [], [], [], [],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3], [], [], [],
  [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 4], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 1, 4], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 5], [],
  [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 1, 5], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 6], [], [], [], [], [],
  [0, 0, 0, 0, 0, 0, 1, 6], [], [], [], [], [], [0, 0, 0, 0, 0, 1, 1, 6], [], [], [], [], [], [0, 0, 0, 0, 0, 3, 6], [], [], [],
  [], [], [0, 0, 0, 0, 1, 3, 6], [], [], [], [], [], [0, 0, 0, 0, 4, 6], [], [], [], [], [], [0, 0, 0, 1, 4, 6], [],
  [], [], [], [], [0, 0, 0, 5, 6], [], [], [], [], [], [0, 0, 1, 5, 6], [], [], [], [], [],
  [0, 0, 6, 6], [], [], [], [], [], [0, 1, 6, 6]]

private theorem cone_18_2_check12 :
    ∀ m : Fin 153, m.val % 2 = 12 % 2 →
      11 * m.val ≤ 153 * 12 →
      (11 * m.val) % 3 = (153 * 12) % 3 →
      KernelCombination cone_18_2_generators (cone_18_2_plans12.getD m.val []) m.val 12 := by
  decide +kernel

theorem cone_18_2 (m k : ℕ) (hpar : m % 2 = k % 2)
    (hcost : 11 * m ≤ 153 * k)
    (hmod : (11 * m) % 3 = (153 * k) % 3) :
    NewPairPartition k 18 m (· = .doubleStar) := by
  refine newPairPartition_of_box (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) kernel_18_2_153_11
    kernel_18_2_0_2 ?_ m k hpar hcost hmod
  intro m k hm hk hp hb hmod
  let j : Fin 13 := ⟨k, hk⟩
  change m % 2 = j.val % 2 at hp
  change 11 * m ≤ 153 * j.val at hb
  change (11 * m) % 3 = (153 * j.val) % 3 at hmod
  change NewPairPartition j.val 18 m (· = .doubleStar)
  clear_value j
  fin_cases j
  · exact (cone_18_2_check0 ⟨m, hm⟩ hp hb hmod).partition cone_18_2_generators_checked
  · exact (cone_18_2_check1 ⟨m, hm⟩ hp hb hmod).partition cone_18_2_generators_checked
  · exact (cone_18_2_check2 ⟨m, hm⟩ hp hb hmod).partition cone_18_2_generators_checked
  · exact (cone_18_2_check3 ⟨m, hm⟩ hp hb hmod).partition cone_18_2_generators_checked
  · exact (cone_18_2_check4 ⟨m, hm⟩ hp hb hmod).partition cone_18_2_generators_checked
  · exact (cone_18_2_check5 ⟨m, hm⟩ hp hb hmod).partition cone_18_2_generators_checked
  · exact (cone_18_2_check6 ⟨m, hm⟩ hp hb hmod).partition cone_18_2_generators_checked
  · exact (cone_18_2_check7 ⟨m, hm⟩ hp hb hmod).partition cone_18_2_generators_checked
  · exact (cone_18_2_check8 ⟨m, hm⟩ hp hb hmod).partition cone_18_2_generators_checked
  · exact (cone_18_2_check9 ⟨m, hm⟩ hp hb hmod).partition cone_18_2_generators_checked
  · exact (cone_18_2_check10 ⟨m, hm⟩ hp hb hmod).partition cone_18_2_generators_checked
  · exact (cone_18_2_check11 ⟨m, hm⟩ hp hb hmod).partition cone_18_2_generators_checked
  · exact (cone_18_2_check12 ⟨m, hm⟩ hp hb hmod).partition cone_18_2_generators_checked

end SarvateZhang
