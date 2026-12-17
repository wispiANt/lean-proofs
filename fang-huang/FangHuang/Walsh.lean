module
public import FangHuang.Core

public section

namespace FangHuang

open Finset
variable {n : ℕ}

theorem chi_sq (s : Finset (Fin n)) (x : Vertex n) : chi s x ^ 2 = 1 := by
  rw [chi, ← prod_pow]
  apply prod_eq_one
  intro i _
  cases x i <;> norm_num

/-- Orthogonality in the vertex index, obtained by expanding a product over coordinates. -/
theorem chi_orthogonal (x y : Vertex n) :
    (∑ s, chi s x * chi s y) = if x = y then (2 : ℝ)^n else 0 := by
  simp only [chi, ← prod_mul_distrib]
  rw [← powerset_univ, ← prod_one_add]
  split
  next h =>
    subst y
    calc
      _ = ∏ _ : Fin n, (2 : ℝ) := by
        apply prod_congr rfl
        intro i _
        cases x i <;> norm_num
      _ = _ := by simp
  next h =>
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp_all

theorem walsh_inversion (f : Vertex n → ℝ) (x : Vertex n) :
    (∑ s, (∑ z, f z * chi s z) * chi s x) = (2 : ℝ)^n * f x := by
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, chi_orthogonal]
  simp [mul_ite, mul_comm]

private theorem mass_eval (F : Finset (Vertex n)) (b : Finset (Fin n) → ℝ) :
    (∑ s, b s * mass F s) = ∑ x ∈ F, ∑ y ∈ F, ∑ s, b s * (chi s x * chi s y) := by
  simp only [mass, sq, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem parseval (F : Finset (Vertex n)) :
    (∑ s, mass F s) = (2 : ℝ)^n * F.card := by
  have h := mass_eval F (fun _ => 1)
  simp only [one_mul, chi_orthogonal] at h
  rw [h]
  calc
    _ = ∑ _x ∈ F, (2 : ℝ)^n := by
      refine sum_congr rfl fun x hx => ?_
      simp [hx]
    _ = _ := by simp [mul_comm]

private theorem chi_antipode (s : Finset (Fin n)) (x : Vertex n) :
    (-1 : ℝ)^s.card * chi s x = chi s (fun i => !(x i)) := by
  rw [← prod_const, chi, chi, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases x i <;> norm_num

theorem antipodal (F : Finset (Vertex n)) :
    0 ≤ ∑ s : Finset (Fin n), (-1 : ℝ)^s.card * mass F s := by
  rw [mass_eval]
  refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
  simp_rw [← mul_assoc, chi_antipode, chi_orthogonal]
  split <;> positivity

private theorem chi_xor (s : Finset (Fin n)) (x y : Vertex n) :
    chi s x * chi s y = chi s (fun i => x i ^^ y i) := by
  unfold chi
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  dsimp only
  rcases Bool.eq_false_or_eq_true (x i) with hx | hx <;>
    rcases Bool.eq_false_or_eq_true (y i) with hy | hy <;> norm_num [hx, hy]

private theorem dist_xor (x y : Vertex n) :
    hammingDist (fun i => x i ^^ y i) (fun _ => false) = hammingDist x y := by
  unfold hammingDist
  congr 1
  ext i
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy]

theorem cost_expansion (a : ℕ → ℝ) (F : Finset (Vertex n)) :
    -(2 : ℝ)^n * cost a F = ∑ s, eig a s * mass F s := by
  rw [mass_eval]
  simp only [cost, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp_rw [chi_xor]
  have h := walsh_inversion (fun z : Vertex n => -a (hammingDist z (fun _ => false)))
    (fun i => x i ^^ y i)
  rw [dist_xor, mul_neg] at h
  rw [neg_mul]
  exact h.symm

theorem first_bound (F : Finset (Vertex n)) :
    (2 : ℝ) * (∑ s : Finset (Fin n) with s.card = 1, mass F s) ≤ (2 : ℝ)^n * F.card := by
  calc
    _ = ∑ s : Finset (Fin n) with s.card = 1, (1 - (-1 : ℝ)^s.card) * mass F s := by
      rw [mul_sum]
      refine sum_congr rfl fun s hs => ?_
      norm_num [(mem_filter.mp hs).2]
    _ ≤ ∑ s : Finset (Fin n), (1 - (-1 : ℝ)^s.card) * mass F s := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro s _ _
      apply mul_nonneg _ (sq_nonneg _)
      rcases neg_one_pow_eq_or ℝ s.card with h | h <;> norm_num [h]
    _ ≤ _ := by
      simp only [sub_mul, one_mul, sum_sub_distrib, parseval]
      exact sub_le_self _ (antipodal F)

theorem mass_zero (C : Finset (Vertex n)) (Q : Finset (Fin n)) (b : Q → Bool)
    (hc : ∀ x : Vertex n, x ∈ C ↔ ∀ i : Q, x i.val = b i)
    (s : Finset (Fin n)) (hs : ¬s ⊆ Q) : mass C s = 0 := by
  obtain ⟨i, hi, hQ⟩ := not_subset.mp hs
  let e : Vertex n := fun j => decide (j = i)
  have he : chi s e = -1 := by
    unfold chi
    rw [← mul_prod_erase _ _ hi]
    have h : (∏ j ∈ s.erase i, if e j then (-1 : ℝ) else 1) = 1 := by
      apply prod_eq_one
      intro j hj
      simp [e, (mem_erase.mp hj).1]
    rw [h]
    simp [e]
  suffices (∑ x ∈ C, chi s x) = 0 by simp [mass, this]
  refine sum_involution (fun x _ j => x j ^^ e j) ?_ ?_ ?_ ?_
  · intro x _
    rw [← chi_xor, he]
    ring
  · intro x _ _ h
    have hh := congrFun h i
    cases hx : x i <;> simp [e, hx] at hh
  · intro x hx
    apply (hc _).mpr
    intro j
    have hji : j.val ≠ i := fun h => hQ (h ▸ j.property)
    simp [e, hji, (hc x).mp hx j]
  · intro x _
    funext j
    dsimp only
    cases x j <;> cases e j <;> rfl

end FangHuang
