module

public import Inducibility.Model

@[expose] public section
noncomputable section
namespace Inducibility.Model
open Finset
open scoped Classical

variable {α : Type} [Fintype α] (M : Model α)

/-- Isolate zero-weight vertices while retaining the required loops. -/
def trim : Model α where
  w := M.w
  pos := M.pos
  total := M.total
  rel i j := i = j ∨ 0 < M.w i ∧ 0 < M.w j ∧ M.rel i j
  refl _ := Or.inl rfl
  symm := by
    rintro i j (e | ⟨hi, hj, h⟩)
    · exact Or.inl e.symm
    · exact Or.inr ⟨hj, hi, M.symm h⟩

@[simp] theorem trim_w (v : α) : M.trim.w v = M.w v := rfl

theorem trim_rel {i j : α} (hi : 0 < M.w i) (hj : 0 < M.w j) :
    M.trim.rel i j ↔ M.rel i j := by
  constructor
  · rintro (rfl | h)
    · exact M.refl _
    · exact h.2.2
  · exact fun h => Or.inr ⟨hi,hj,h⟩

theorem trim_d_of_pos {v : α} (hv : 0 < M.w v) : M.trim.d v = M.d v := by
  unfold d
  refine sum_congr rfl fun a _ => ?_
  rcases (M.pos a).eq_or_lt with h | h
  · simp [← h]
  · simp [A, M.trim_rel hv h]

theorem trim_d_of_zero {v : α} (hv : M.w v = 0) : M.trim.d v = 0 := by
  refine sum_eq_zero fun a _ => ?_
  by_cases e : v = a
  · subst a; simp [hv]
  · simp [A, trim, hv, e]

theorem trim_d_le {Δ : ℝ} (hΔ : 0 ≤ Δ) (h : ∀ v, 0 < M.w v → M.d v ≤ Δ) (v : α) :
    M.trim.d v ≤ Δ := by
  rcases (M.pos v).eq_or_lt with hv | hv
  · rw [M.trim_d_of_zero hv.symm]; exact hΔ
  · rw [M.trim_d_of_pos hv]; exact h _ hv

@[simp] theorem trim_p : M.trim.p = M.p := by
  unfold p
  refine sum_congr rfl fun a _ => ?_
  rcases (M.pos a).eq_or_lt with h | h
  · simp [← h]
  · simp [M.trim_d_of_pos h]

@[simp] theorem trim_H (n : ℕ) : M.trim.H n = M.H n := by
  unfold H
  refine sum_congr rfl fun x _ => ?_
  change M.mass x • _ = _
  by_cases h : M.mass x = 0
  · simp [h]
  have hp (i : Fin n) : 0 < M.w (x i) := by
    exact lt_of_le_of_ne (M.pos _) (fun he => h (prod_eq_zero (mem_univ i) he.symm))
  have he : M.trim.pairs x = M.pairs x := by
    unfold pairs
    refine filter_congr fun e _ => ?_
    simp only [M.trim_rel (hp _) (hp _)]
  rw [he]

@[simp] theorem trim_S (n : ℕ) : M.trim.S n = M.S n := by simp [S]

end Inducibility.Model
