module

public import SavEight.Bridge

@[expose] public section

/-!
# The quantities of a doubly regular tournament
-/

namespace SavchenkoEight
open Finset Matrix
open scoped Classical

variable {V : Type*} [Fintype V]

/-! ### The quantities of a doubly regular tournament -/

section
variable {A : Matrix V V ℚ} (h : IsSign A) (dr : ∀ i j, i ≠ j → mM A i j = -1)
include h dr

theorem dr_M : mM A = ord V • 1 - mJ := by
  ext i j
  by_cases e : i = j
  · subst e; rw [h.M_diag]; simp [mJ]
  · rw [dr i j e]; simp [mJ, e]
theorem dr_L : mL A = ord V ^ 2 • 1 - ord V • mJ := by
  rw [mL, dr_M h dr]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, JJ]; module
theorem dr_entry (i j : V) : mM A i j = -1 + if i = j then ord V else 0 := by
  rw [dr_M h dr]; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, mJ, smul_eq_mul]
  split_ifs <;> ring
theorem dr_S4 : S4 A = ord V ^ 2 * (ord V - 1) := by
  rw [← h.trace_L, dr_L h dr]
  simp only [trace_sub, trace_smul, Tri.trace_I, Tri.trace_J, smul_eq_mul]; ring
theorem dr_S6 : S6 A = ord V ^ 3 * (ord V - 1) := by
  have e : mM A * mL A = ord V ^ 3 • 1 - ord V ^ 2 • mJ := by
    rw [dr_L h dr, dr_M h dr]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, JJ]; module
  rw [← h.trace_ML, e]
  simp only [trace_sub, trace_smul, Tri.trace_I, Tri.trace_J, smul_eq_mul]; ring
theorem dr_S8 : S8 A = ord V ^ 4 * (ord V - 1) := by
  have e : mL A * mL A = ord V ^ 4 • 1 - ord V ^ 3 • mJ := by
    rw [dr_L h dr]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, JJ]; module
  rw [← h.trace_LL, e]
  simp only [trace_sub, trace_smul, Tri.trace_I, Tri.trace_J, smul_eq_mul]; ring
theorem dr_pow (k : ℕ) : ∑ i, ∑ j, mM A i j ^ k =
    ord V ^ 2 * (-1) ^ k + ord V * ((ord V - 1) ^ k - (-1) ^ k) := by
  have e : ∀ i j, mM A i j ^ k = (-1) ^ k + if i = j then (ord V - 1) ^ k - (-1) ^ k else 0 := by
    intro i j; rw [dr_entry h dr]
    split_ifs
    · rw [show -1 + ord V = ord V - 1 by ring]; ring
    · simp
  simp only [e, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
  simp only [ord]; ring
theorem dr_Y : Y A = ord V * (ord V * (ord V - 1)) ^ 2 := by
  have e : ∀ v, mL A v v = ord V * (ord V - 1) := by
    intro v; rw [dr_L h dr]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, mJ, smul_eq_mul]; ring
  simp only [Y, e, sum_const, card_univ, nsmul_eq_mul]; simp only [ord]
theorem dr_Th : Th A = -S4 A := by
  rw [← h.sum_AN, Th, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · subst e; rw [h.diag]; ring
  · rw [dr i j e]; ring
theorem dr_X : X A = S4 A := by
  rw [← h.sum_AN, X]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · subst e; rw [h.diag]; ring
  · rw [dr i j e]; ring
end

/-- A regular tournament with at least three vertices contains a cyclic triangle. -/
theorem exists_triangle (T : Tournament V) (hT : T.Regular) (hn : 2 ≤ Fintype.card V) :
    ∃ a b c, T.arc a b ∧ T.arc b c ∧ T.arc c a := by
  have h := (isSign_iff T).mp hT
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := this
  have e := h.Q_entry v v
  rw [h.N_diag, h.M_diag, h.diag, (Powers.mk' h.B_sq).three] at e
  have n2 : (2 : ℚ) ≤ ord V := by unfold ord; exact_mod_cast hn
  have pos : ∑ x, ∑ y, bOf (sgn T) v x * bOf (sgn T) x y * bOf (sgn T) y v ≠ 0 := by
    rw [e]; simp only [ite_true]; nlinarith
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero pos
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero hx
  simp only [arc_ind] at hy
  refine ⟨v, x, y, ?_, ?_, ?_⟩ <;> by_contra hc <;> simp [hc] at hy

end SavchenkoEight
