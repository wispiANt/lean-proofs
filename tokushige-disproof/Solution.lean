module

public import Tokushige
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
open Finset
namespace EF

def large (n t : ℕ) : Family n := univ.filter fun X => t ≤ X.card

theorem three_sets : large 3 2 = {{0,1}, {0,2}, {1,2}, univ} := by
  decide +kernel

theorem mass_three (x : ℝ) : μ x (large 3 2) = x^2 * (3 - 2*x) := by
  rw [three_sets, μ, sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  norm_num
  ring

def triple (n t : ℕ) (i : Fin 3) : Family n :=
  if i = 0 then large n t else {univ}

theorem cross_triple (n t : ℕ) : Cross t (triple n t) := by
  intro X h
  have h₀ : t ≤ (X 0).card := by
    simpa [triple, large] using h 0
  have eq : (univ.filter fun x => ∀ i, x ∈ X i) = X 0 := by
    ext x
    rw [mem_filter]
    refine ⟨fun hx => hx.2 0, fun hx => ⟨mem_univ _, ?_⟩⟩
    intro i
    by_cases hi : i = 0
    · exact hi.symm ▸ hx
    · have hi' : X i = univ := by simpa [triple, hi] using h i
      rw [hi']
      exact mem_univ _
  rwa [eq]

theorem mass_full (n : ℕ) (y : ℝ) : μ y ({univ} : Family n) = y^n := by
  simp [μ]

noncomputable def biases (x y : ℝ) (i : Fin 3) := if i = 0 then x else y

theorem products (n t : ℕ) (x y : ℝ) :
    (∏ i, μ (biases x y i) (triple n t i)) = μ x (large n t) * y^n * y^n ∧
    (∏ i, (biases x y i)^t) = x^t * y^t * y^t := by
  simp [Fin.prod_univ_succ, triple, biases, mass_full, mul_assoc, sq]

theorem ratio_three :
    (∏ i, μ (biases (1/100) (59/100) i) (triple 3 2 i)) /
      (∏ i, (biases (1/100) (59/100) i)^2) = 518669/500000 ∧
    (1 : ℝ) < 518669/500000 := by
  obtain ⟨a, b⟩ := products 3 2 (1/100) (59/100)
  rw [a, b, mass_three]
  norm_num


theorem strict_three :
    (∏ i, (biases (1/100) (59/100) i)^2) <
      ∏ i, μ (biases (1/100) (59/100) i) (triple 3 2 i) := by
  obtain ⟨a, b⟩ := products 3 2 (1/100) (59/100)
  rw [a, b, mass_three]
  norm_num

theorem unequal_disproof : ¬ UnequalBound := by
  intro h
  have hr : (3 : ℝ) > 1 / (1 - 3/5) := by norm_num
  have ht : threshold (3/5) 3 = 22/9 := by norm_num [threshold]
  have hlt : (2 : ℝ) < threshold (3/5) 3 := by rw [ht]; norm_num
  apply (not_le.mpr strict_three)
  exact h 3 3 2 (by decide) (by decide) (by decide) (3/5) (by norm_num)
    (by norm_num) (by simpa using hr.le) (by simpa using hlt.le)
    (biases (1/100) (59/100)) (by intro i; unfold biases; split <;> norm_num)
    _ (cross_triple 3 2)

theorem five_sets : large 5 4 =
    {{0,1,2,3}, {0,1,2,4}, {0,1,3,4}, {0,2,3,4}, {1,2,3,4}, univ} := by
  decide +kernel

theorem mass_five (x : ℝ) : μ x (large 5 4) = x^4 * (5 - 4*x) := by
  rw [five_sets, μ, sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  norm_num
  ring

theorem ratio_five :
    (∏ i, μ (biases (1/10) (49/100) i) (triple 5 4 i)) /
      (∏ i, (biases (1/10) (49/100) i)^4) = 55223/50000 ∧
    (1 : ℝ) < 55223/50000 := by
  obtain ⟨a, b⟩ := products 5 4 (1/10) (49/100)
  rw [a, b, mass_five]
  norm_num

/-- Even a ceiling of one half permits a strict violation at the threshold. -/
theorem half_witness :
    let b : ℝ := 1/2
    let p := biases (1/10) (49/100)
    2 ≤ (3 : ℕ) ∧ 1 ≤ (4 : ℕ) ∧ 4 ≤ (5 : ℕ) ∧
    0 < b ∧ b ≤ 1/2 ∧ b < 1 ∧ (3 : ℝ) ≥ 1 / (1-b) ∧
    threshold b 3 = 4 ∧ (∀ i, 0 < p i ∧ p i < b) ∧ Cross 4 (triple 5 4) ∧
    (∏ i, (p i)^4) < ∏ i, μ (p i) (triple 5 4 i) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by norm_num, le_rfl, by norm_num,
    by norm_num, by norm_num [threshold], ?_, cross_triple 5 4, ?_⟩
  · intro i
    unfold biases
    split <;> norm_num
  · obtain ⟨a, b⟩ := products 5 4 (1/10) (49/100)
    rw [a, b, mass_five]
    norm_num

end EF
