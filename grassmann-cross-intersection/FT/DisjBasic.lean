module

public import FT.Counts
public import FT.SpectrumDefs

@[expose] public section

/-! Biregularity and adjointness of rectangular disjoint averages. -/
open Module Finset
open scoped Classical
namespace FT

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {a b : ℕ}

theorem disjAvg_add (a : ℕ) (f g : Gr K V b → ℝ) :
    disjAvg a (f + g) = disjAvg a f + disjAvg a g := by
  ext
  simp [disjAvg, sum_add_distrib, add_div]

theorem disjAvg_sub (a : ℕ) (f g : Gr K V b → ℝ) :
    disjAvg a (f - g) = disjAvg a f - disjAvg a g := by
  ext
  simp [disjAvg, sum_sub_distrib, sub_div]

theorem disjAvg_smul (a : ℕ) (c : ℝ) (f : Gr K V b → ℝ) :
    disjAvg a (c • f) = c • disjAvg a f := by
  ext
  simp [disjAvg, ← mul_sum, ← mul_div_assoc]

theorem disjAvg_one (hab : a+b ≤ finrank K V) :
    disjAvg a (1 : Gr K V b → ℝ) = 1 := by
  ext A
  have h : (↑(neighbors b A.val).card : ℝ) ≠ 0 := by exact_mod_cast (disj_card_pos A hab).ne'
  simp [disjAvg, h]

private theorem weighted_edges (f : Gr K V b → ℝ) (g : Gr K V a → ℝ) :
    (∑ A : Gr K V a, (∑ B ∈ neighbors b A.val, f B) * g A) =
      ∑ B : Gr K V b, (∑ A ∈ neighbors a B.val, g A) * f B := by
  simp only [neighbors, sum_mul, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  apply sum_congr rfl
  intro A _
  simp only [disjoint_comm (a := A.val), mul_comm, mul_ite, mul_zero]

private theorem disj_num (A : Gr K V a) (f : Gr K V b → ℝ) (g : Gr K V a → ℝ) :
    ip (disjAvg a f) g =
      (∑ A' : Gr K V a, (∑ B ∈ neighbors b A'.val, f B) * g A') /
      ((Fintype.card (Gr K V a) : ℝ) * (neighbors b A.val).card) := by
  unfold ip avg disjAvg
  simp_rw [div_mul_eq_mul_div, fun A' : Gr K V a => disj_card_eq A' A b]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul]
  ring

theorem disjAvg_adjoint (_hab : a+b ≤ finrank K V) (f : Gr K V b → ℝ) (g : Gr K V a → ℝ) :
    ip (disjAvg a f) g = ip f (disjAvg b g) := by
  have hsym : ip f (disjAvg b g) = ip (disjAvg b g) f := by simp only [ip, mul_comm]
  rw [hsym]
  by_cases hA : Nonempty (Gr K V a)
  · obtain ⟨A⟩ := hA
    by_cases hB : Nonempty (Gr K V b)
    · obtain ⟨B⟩ := hB
      have he := weighted_edges (1 : Gr K V b → ℝ) (1 : Gr K V a → ℝ)
      simp only [Pi.one_apply, sum_const, nsmul_eq_mul, mul_one] at he
      simp_rw [fun A' : Gr K V a => disj_card_eq A' A b,
        fun B' : Gr K V b => disj_card_eq B' B a] at he
      simp only [sum_const, card_univ, nsmul_eq_mul] at he
      rw [disj_num A, disj_num B, he, weighted_edges]
    · let := not_nonempty_iff.mp hB
      simp [ip, avg, disjAvg, neighbors]
  · let := not_nonempty_iff.mp hA
    simp [ip, avg, disjAvg, neighbors]

theorem avg_disjAvg (hab : a+b ≤ finrank K V) (f : Gr K V b → ℝ) :
    avg (disjAvg a f) = avg f := by
  have h := disjAvg_adjoint hab f 1
  rw [disjAvg_one (show b+a ≤ finrank K V by omega)] at h
  simpa [ip] using h

end FT
