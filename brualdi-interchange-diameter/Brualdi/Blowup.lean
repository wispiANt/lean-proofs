module

public import Brualdi.ColumnLift

@[expose] public section

open Finset
namespace BipartiteFeedback

variable {R C : Type} [DecidableEq R] [DecidableEq C]

lemma transpose_cover (A : R → C → ℤ) {B : R → C → ℤ}
    (h : B ∈ AddSubmonoid.closure (alternatingRects A)) :
    (fun x i => B i x) ∈ AddSubmonoid.closure (alternatingRects (fun x i => A i x)) := by
  induction h using AddSubmonoid.closure_induction with
  | mem B h =>
    obtain ⟨i, j, x, y, hix, hiy, hjx, hjy, rfl⟩ := h
    apply AddSubmonoid.subset_closure
    refine ⟨x, y, i, j, hix, hjx, hiy, hjy, ?_⟩
    funext z k
    simp only [signRect, Pi.sub_apply, signCell, and_comm]
    abel
  | zero => exact zero_mem _
  | add _ _ _ _ hx hy => exact add_mem hx hy

/-- Distribute a cover of multiplicity b*d over b row copies and d column copies. -/
theorem product_lift
    {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] (A : R → C → ℤ)
    (sign : ∀ i x, A i x = 1 ∨ A i x = -1) (b d : ℕ)
    (h : (b*d) • A ∈ AddSubmonoid.closure (alternatingRects A)) :
    (fun (i : R × Fin b) (x : C × Fin d) => A i.1 x.1) ∈ AddSubmonoid.closure
      (alternatingRects (fun (i : R × Fin b) (x : C × Fin d) => A i.1 x.1)) := by
  let U := fun i (x : C × Fin d) => A i x.1
  have h₁ : b • U ∈ AddSubmonoid.closure (alternatingRects U) := column_lift A sign b d h
  have h₂ : (1*b) • (fun x i => U i x) ∈
      AddSubmonoid.closure (alternatingRects (fun x i => U i x)) := by
    rw [one_mul]
    exact transpose_cover U h₁
  have h₃ := column_lift (fun x i => U i x) (fun x i => sign i x.1) 1 b h₂
  rw [one_smul] at h₃
  exact transpose_cover _ h₃

private lemma sum_copies_cell {b d : ℕ} (i : R × Fin b) (x : C × Fin d) (j : R) (y : C) :
    ∑ u, ∑ v, signCell i x (j,u) (y,v) = signCell i.1 x.1 j y := by
  obtain ⟨i,u⟩ := i
  obtain ⟨x,v⟩ := x
  by_cases hi : i = j <;> by_cases hx : x = y <;>
    simp [signCell, hi, hx, ite_and, sum_ite_irrel]

private lemma sum_copies_cover (A : R → C → ℤ) {b d : ℕ}
    {B : R × Fin b → C × Fin d → ℤ}
    (h : B ∈ AddSubmonoid.closure
      (alternatingRects (fun (i : R × Fin b) (x : C × Fin d) => A i.1 x.1))) :
    (fun i x => ∑ u, ∑ v, B (i,u) (x,v)) ∈ AddSubmonoid.closure (alternatingRects A) := by
  induction h using AddSubmonoid.closure_induction with
  | mem B h =>
    obtain ⟨i, j, x, y, hix, hiy, hjx, hjy, rfl⟩ := h
    apply AddSubmonoid.subset_closure
    refine ⟨i.1, j.1, x.1, y.1, hix, hiy, hjx, hjy, ?_⟩
    funext k z
    simp only [signRect, Pi.sub_apply, sum_sub_distrib, sum_copies_cell]
  | zero =>
    simp only [Pi.zero_apply, sum_const_zero]
    exact zero_mem _
  | add _ _ _ _ hx hy =>
    simp only [Pi.add_apply, sum_add_distrib]
    exact add_mem hx hy

/-- Project a decomposition by summing over the copies of each cell. -/
theorem product_project {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (A : R → C → ℤ)
    (_sign : ∀ i x, A i x = 1 ∨ A i x = -1) (b d : ℕ)
    (h : (fun (i : R × Fin b) (x : C × Fin d) => A i.1 x.1) ∈ AddSubmonoid.closure
      (alternatingRects (fun (i : R × Fin b) (x : C × Fin d) => A i.1 x.1))) :
    (b*d) • A ∈ AddSubmonoid.closure (alternatingRects A) := by
  convert sum_copies_cover A h using 1
  funext i x
  simp [mul_assoc]

/-- Exact decomposition after repeating both parts is equivalent to a
multiple integral cover of the original sign matrix. -/
theorem product_cover_iff {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (A : R → C → ℤ) (sign : ∀ i x, A i x = 1 ∨ A i x = -1) (b d : ℕ) :
    (fun (i : R × Fin b) (x : C × Fin d) => A i.1 x.1) ∈ AddSubmonoid.closure
      (alternatingRects (fun (i : R × Fin b) (x : C × Fin d) => A i.1 x.1)) ↔
    (b*d) • A ∈ AddSubmonoid.closure (alternatingRects A) := by
  exact ⟨product_project A sign b d, product_lift A sign b d⟩

end BipartiteFeedback
