module

public import SarvateZhang.KernelLift
public import SarvateZhang.Kernels.Order6

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[expose] public section

namespace SarvateZhang

-- Generated finite certificate data and their verification.
private def cone_6_1_generators : List (ℕ × ℕ) := [(3, 1), (9, 3), (15, 5), (21, 7), (27, 9), (30, 8), (0, 2)]

private theorem cone_6_1_generators_checked :
    ∀ g ∈ cone_6_1_generators, NewPairPartition g.2 6 g.1 (· = .star) := by
  intro g hg
  simp only [cone_6_1_generators, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact kernel_6_1_3_1
  · exact kernel_6_1_9_3
  · exact kernel_6_1_15_5
  · exact kernel_6_1_21_7
  · exact kernel_6_1_27_9
  · exact kernel_6_1_30_8
  · exact kernel_6_1_0_2

private def cone_6_1_plans0 : List (List ℕ) := []

private theorem cone_6_1_check0 :
    ∀ m : Fin 30, m.val % 2 = 0 % 2 →
      4 * m.val ≤ 15 * 0 →
      (4 * m.val) % 3 = (15 * 0) % 3 →
      m.val % 6 = 3 ∧ 0 % 2 = 1 →
      KernelCombination cone_6_1_generators (cone_6_1_plans0.getD m.val []) m.val 0 := by
  decide +kernel

private def cone_6_1_plans1 : List (List ℕ) := [[], [], [], [0]]

private theorem cone_6_1_check1 :
    ∀ m : Fin 30, m.val % 2 = 1 % 2 →
      4 * m.val ≤ 15 * 1 →
      (4 * m.val) % 3 = (15 * 1) % 3 →
      m.val % 6 = 3 ∧ 1 % 2 = 1 →
      KernelCombination cone_6_1_generators (cone_6_1_plans1.getD m.val []) m.val 1 := by
  decide +kernel

private def cone_6_1_plans2 : List (List ℕ) := [[6], [], [], [], [], [], [0, 0]]

private theorem cone_6_1_check2 :
    ∀ m : Fin 30, m.val % 2 = 2 % 2 →
      4 * m.val ≤ 15 * 2 →
      (4 * m.val) % 3 = (15 * 2) % 3 →
      m.val % 6 = 3 ∧ 2 % 2 = 1 →
      KernelCombination cone_6_1_generators (cone_6_1_plans2.getD m.val []) m.val 2 := by
  decide +kernel

private def cone_6_1_plans3 : List (List ℕ) := [[], [], [], [0, 6], [], [], [], [], [], [0, 0, 0]]

private theorem cone_6_1_check3 :
    ∀ m : Fin 30, m.val % 2 = 3 % 2 →
      4 * m.val ≤ 15 * 3 →
      (4 * m.val) % 3 = (15 * 3) % 3 →
      m.val % 6 = 3 ∧ 3 % 2 = 1 →
      KernelCombination cone_6_1_generators (cone_6_1_plans3.getD m.val []) m.val 3 := by
  decide +kernel

private def cone_6_1_plans4 : List (List ℕ) := [[6, 6], [], [], [], [], [], [0, 0, 6], [], [], [], [], [], [0, 0, 0, 0]]

private theorem cone_6_1_check4 :
    ∀ m : Fin 30, m.val % 2 = 4 % 2 →
      4 * m.val ≤ 15 * 4 →
      (4 * m.val) % 3 = (15 * 4) % 3 →
      m.val % 6 = 3 ∧ 4 % 2 = 1 →
      KernelCombination cone_6_1_generators (cone_6_1_plans4.getD m.val []) m.val 4 := by
  decide +kernel

private def cone_6_1_plans5 : List (List ℕ) := [[], [], [], [0, 6, 6], [], [], [], [], [], [0, 0, 0, 6], [], [], [], [], [], [0, 0, 0, 0, 0]]

private theorem cone_6_1_check5 :
    ∀ m : Fin 30, m.val % 2 = 5 % 2 →
      4 * m.val ≤ 15 * 5 →
      (4 * m.val) % 3 = (15 * 5) % 3 →
      m.val % 6 = 3 ∧ 5 % 2 = 1 →
      KernelCombination cone_6_1_generators (cone_6_1_plans5.getD m.val []) m.val 5 := by
  decide +kernel

private def cone_6_1_plans6 : List (List ℕ) := [[6, 6, 6], [], [], [], [], [], [0, 0, 6, 6], [], [], [], [], [], [0, 0, 0, 0, 6], [], [], [],
  [], [], [0, 0, 0, 0, 0, 0]]

private theorem cone_6_1_check6 :
    ∀ m : Fin 30, m.val % 2 = 6 % 2 →
      4 * m.val ≤ 15 * 6 →
      (4 * m.val) % 3 = (15 * 6) % 3 →
      m.val % 6 = 3 ∧ 6 % 2 = 1 →
      KernelCombination cone_6_1_generators (cone_6_1_plans6.getD m.val []) m.val 6 := by
  decide +kernel

private def cone_6_1_plans7 : List (List ℕ) := [[], [], [], [0, 6, 6, 6], [], [], [], [], [], [0, 0, 0, 6, 6], [], [], [], [], [], [0, 0, 0, 0, 0, 6],
  [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0]]

private theorem cone_6_1_check7 :
    ∀ m : Fin 30, m.val % 2 = 7 % 2 →
      4 * m.val ≤ 15 * 7 →
      (4 * m.val) % 3 = (15 * 7) % 3 →
      m.val % 6 = 3 ∧ 7 % 2 = 1 →
      KernelCombination cone_6_1_generators (cone_6_1_plans7.getD m.val []) m.val 7 := by
  decide +kernel

private def cone_6_1_plans8 : List (List ℕ) := [[6, 6, 6, 6], [], [], [], [], [], [0, 0, 6, 6, 6], [], [], [], [], [], [0, 0, 0, 0, 6, 6], [], [], [],
  [], [], [0, 0, 0, 0, 0, 0, 6], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0]]

private theorem cone_6_1_check8 :
    ∀ m : Fin 30, m.val % 2 = 8 % 2 →
      4 * m.val ≤ 15 * 8 →
      (4 * m.val) % 3 = (15 * 8) % 3 →
      m.val % 6 = 3 ∧ 8 % 2 = 1 →
      KernelCombination cone_6_1_generators (cone_6_1_plans8.getD m.val []) m.val 8 := by
  decide +kernel

private def cone_6_1_plans9 : List (List ℕ) := [[], [], [], [0, 6, 6, 6, 6], [], [], [], [], [], [0, 0, 0, 6, 6, 6], [], [], [], [], [], [0, 0, 0, 0, 0, 6, 6],
  [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 6], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0]]

private theorem cone_6_1_check9 :
    ∀ m : Fin 30, m.val % 2 = 9 % 2 →
      4 * m.val ≤ 15 * 9 →
      (4 * m.val) % 3 = (15 * 9) % 3 →
      m.val % 6 = 3 ∧ 9 % 2 = 1 →
      KernelCombination cone_6_1_generators (cone_6_1_plans9.getD m.val []) m.val 9 := by
  decide +kernel

theorem cone_6_1 (m k : ℕ) (hpar : m % 2 = k % 2)
    (hcost : 4 * m ≤ 15 * k)
    (hmod : (4 * m) % 3 = (15 * k) % 3) (hI : m % 6 = 3 ∧ k % 2 = 1) :
    NewPairPartition k 6 m (· = .star) := by
  refine newPairPartition_of_box_invariant (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) kernel_6_1_30_8
    kernel_6_1_0_2 (fun m k => m % 6 = 3 ∧ k % 2 = 1)
    (by intro a b ha hb hi; omega) (by intro a b hb hi; omega) ?_ m k hpar hcost hmod hI
  intro m k hm hk hp hb hmod hI
  let j : Fin 10 := ⟨k, hk⟩
  change m % 2 = j.val % 2 at hp
  change 4 * m ≤ 15 * j.val at hb
  change (4 * m) % 3 = (15 * j.val) % 3 at hmod
  change m % 6 = 3 ∧ j.val % 2 = 1 at hI
  change NewPairPartition j.val 6 m (· = .star)
  clear_value j
  fin_cases j
  · exact (cone_6_1_check0 ⟨m, hm⟩ hp hb hmod hI).partition cone_6_1_generators_checked
  · exact (cone_6_1_check1 ⟨m, hm⟩ hp hb hmod hI).partition cone_6_1_generators_checked
  · exact (cone_6_1_check2 ⟨m, hm⟩ hp hb hmod hI).partition cone_6_1_generators_checked
  · exact (cone_6_1_check3 ⟨m, hm⟩ hp hb hmod hI).partition cone_6_1_generators_checked
  · exact (cone_6_1_check4 ⟨m, hm⟩ hp hb hmod hI).partition cone_6_1_generators_checked
  · exact (cone_6_1_check5 ⟨m, hm⟩ hp hb hmod hI).partition cone_6_1_generators_checked
  · exact (cone_6_1_check6 ⟨m, hm⟩ hp hb hmod hI).partition cone_6_1_generators_checked
  · exact (cone_6_1_check7 ⟨m, hm⟩ hp hb hmod hI).partition cone_6_1_generators_checked
  · exact (cone_6_1_check8 ⟨m, hm⟩ hp hb hmod hI).partition cone_6_1_generators_checked
  · exact (cone_6_1_check9 ⟨m, hm⟩ hp hb hmod hI).partition cone_6_1_generators_checked

end SarvateZhang
