module

public import FT.Counts
public import FT.SpectrumFilter

@[expose] public section

/-! One-step inclusion averages and their action on containment indicators. -/
noncomputable section
open Module Finset
open scoped Classical

namespace FT

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k j : ℕ}

def shadow (h : ℕ) (F : Finset (Gr K V k)) : Finset (Gr K V h) :=
  univ.filter fun A => ∃ B ∈ F, B.val ≤ A.val

@[simp] theorem mem_shadow {h : ℕ} (F : Finset (Gr K V k)) (A : Gr K V h) :
    A ∈ shadow h F ↔ ∃ B ∈ F, B.val ≤ A.val := by simp [shadow]

namespace Shadow

local notation "Q" => qnum (Fintype.card K)
local notation "N" => finrank K V

def up (k : ℕ) : (Gr K V k → ℝ) →ₗ[ℝ] (Gr K V (k+1) → ℝ) where
  toFun f A := (∑ B ∈ inside k A.val, f B) / Q (k+1)
  map_add' f g := by ext; simp [sum_add_distrib, add_div]
  map_smul' t f := by ext; simp [← mul_sum, ← mul_div_assoc]

def down (k : ℕ) : (Gr K V (k+1) → ℝ) →ₗ[ℝ] (Gr K V k → ℝ) where
  toFun f B := (∑ A ∈ star (k+1) B.val, f A) / Q (N-k)
  map_add' f g := by ext; simp [sum_add_distrib, add_div]
  map_smul' t f := by ext; simp [← mul_sum, ← mul_div_assoc]

theorem up_apply (f : Gr K V k → ℝ) (A : Gr K V (k+1)) :
    up k f A = (∑ B ∈ inside k A.val, f B) / Q (k+1) := rfl

theorem down_apply (g : Gr K V (k+1) → ℝ) (B : Gr K V k) :
    down k g B = (∑ A ∈ star (k+1) B.val, g A) / Q (N-k) := rfl

theorem edges (f : Gr K V k → ℝ) (g : Gr K V (k+1) → ℝ) :
    (∑ A : Gr K V (k+1), (∑ B ∈ inside k A.val, f B) * g A) =
      ∑ B : Gr K V k, (∑ A ∈ star (k+1) B.val, g A) * f B := by
  simp only [inside, star, sum_mul, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  apply sum_congr rfl
  intro A _
  simp only [mul_comm, mul_ite, mul_zero]

private theorem low_count {l : ℕ} (A : Submodule K V) (hA : finrank K A ≤ l) :
    ((inside l A).card : ℝ) = if finrank K A = l then 1 else 0 := by
  split_ifs with he
  · have hh : inside l A = {⟨A, he⟩} := by
      ext B
      simp only [inside, mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun h => Subtype.ext (Submodule.eq_of_le_of_finrank_eq h (B.property.trans he.symm)), ?_⟩
      rintro rfl
      exact le_rfl
    simp [hh]
  · have hh : inside l A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B h
      have hh := Submodule.finrank_mono (mem_filter.mp h).2
      rw [B.property] at hh
      exact he (le_antisymm hA hh)
    simp [hh]

private theorem high_count {l : ℕ} (A : Submodule K V) (hA : l ≤ finrank K A) :
    ((star l A).card : ℝ) = if finrank K A = l then 1 else 0 := by
  split_ifs with he
  · have hh : star l A = {⟨A, he⟩} := by
      ext B
      simp only [star, mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun h => Subtype.ext (Submodule.eq_of_le_of_finrank_eq h (he.trans B.property.symm)).symm, ?_⟩
      rintro rfl
      exact le_rfl
    simp [hh]
  · have hh : star l A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B h
      have hh := Submodule.finrank_mono (mem_filter.mp h).2
      rw [B.property] at hh
      exact he (le_antisymm hh hA)
    simp [hh]

private lemma lower_sum (S : Submodule K V) (B : Gr K V k) :
    (∑ T ∈ inside j S, inc k T.val B) = ((inside j (S ⊓ B.val)).card : ℝ) := by
  unfold inc
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simp [inside, filter_filter, le_inf_iff]

private lemma upper_sum (S : Submodule K V) (B : Gr K V k) :
    (∑ A ∈ star (k+1) B.val, inc (k+1) S A) = ((star (k+1) (B.val ⊔ S)).card : ℝ) := by
  unfold inc
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simp [star, filter_filter, sup_le_iff]

/-- When the deficit is positive, the count of extensions equals
the number of hyperplanes of the test subspace contained in the input. -/
theorem count_off (S : Submodule K V) (hS : finrank K S = j+1)
    (B : Gr K V k) (h : ¬S ≤ B.val) :
    (∑ A ∈ star (k+1) B.val, inc (k+1) S A) = ∑ T ∈ inside j S, inc k T.val B := by
  have hlt : S ⊓ B.val < S := lt_of_le_not_ge inf_le_left (fun t => h (t.trans inf_le_right))
  have hi := Submodule.finrank_lt_finrank_of_lt hlt
  have he := Submodule.finrank_sup_add_finrank_inf_eq B.val S
  rw [inf_comm, B.property] at he
  rw [upper_sum, lower_sum, low_count _ (by omega), high_count _ (by omega)]
  split_ifs <;> first | rfl | omega

end Shadow
end FT
