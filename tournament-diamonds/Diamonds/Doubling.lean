module

public import Diamonds.Exchange
public import Diamonds.Defs
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Doubling skew conference matrices, and the vertices for the exchange
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace TournamentDiamonds
open Finset Matrix

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- The double of `c`. -/
def dbl (c : Matrix H H ℤ) : Matrix (H ⊕ H) (H ⊕ H) ℤ := fromBlocks c (c + 1) (c - 1) (-c)

theorem IsSkewConference.dbl {c : Matrix H H ℤ} (h : IsSkewConference c) :
    IsSkewConference (dbl c) := by
  have hs := h.skew
  have ho := h.orth
  rw [hs] at ho
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (i | i) <;> simp [TournamentDiamonds.dbl, h.zero]
  · rintro (i | i) (j | j) ne
    · exact h.sign i j (fun e => ne (by rw [e]))
    · by_cases e : i = j
      · subst e; simp [TournamentDiamonds.dbl, h.zero]
      · simpa [TournamentDiamonds.dbl, e] using h.sign i j e
    · by_cases e : i = j
      · subst e; simp [TournamentDiamonds.dbl, h.zero]
      · simpa [TournamentDiamonds.dbl, e] using h.sign i j e
    · have := h.sign i j (fun e => ne (by rw [e]))
      simp only [TournamentDiamonds.dbl, fromBlocks_apply₂₂, Matrix.neg_apply]; omega
  · simp only [TournamentDiamonds.dbl, fromBlocks_transpose, fromBlocks_neg, transpose_add,
      transpose_sub, transpose_neg, transpose_one, hs]
    congr 1 <;> abel
  · have hs2 : (TournamentDiamonds.dbl c)ᵀ = fromBlocks (-c) (-c - 1) (-c + 1) c := by
      simp only [TournamentDiamonds.dbl, fromBlocks_transpose, transpose_add,
        transpose_sub, transpose_neg, transpose_one, hs, neg_neg]
    have hc : c * c = -(((Fintype.card H : ℤ) - 1) • (1 : Matrix H H ℤ)) := by
      rw [← ho]; noncomm_ring
    rw [hs2, TournamentDiamonds.dbl, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul]
    congr 1
    · simp only [Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add, hc, Matrix.one_mul, Matrix.mul_one,
        Fintype.card_sum]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.zero_apply]
      push_cast; ring
    · simp only [Matrix.mul_sub, Matrix.mul_neg, Matrix.add_mul, hc, Matrix.one_mul, Matrix.mul_one]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.zero_apply]
      push_cast; ring
    · simp only [Matrix.mul_neg, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_add, hc, Matrix.one_mul,
        Matrix.mul_one]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.zero_apply]
      push_cast; ring
    · simp only [Matrix.mul_sub, Matrix.mul_neg, Matrix.sub_mul, Matrix.neg_mul, hc, Matrix.one_mul,
        Matrix.mul_one, Fintype.card_sum]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.zero_apply]
      push_cast; ring

/-! ### Removing three vertices -/

section remove
variable {C : Matrix H H ℤ}

theorem IsSkewConference.skew' (h : IsSkewConference C) (i j : H) : C j i = - C i j :=
  congrFun (congrFun h.skew i) j

theorem IsSkewConference.sq' (h : IsSkewConference C) {i j : H} (ne : i ≠ j) :
    (C i j : ℚ) ^ 2 = 1 := by
  rcases h.sign i j ne with e | e <;> rw [e] <;> norm_num

theorem IsSkewConference.mul' (h : IsSkewConference C) (i j : H) :
    ∑ k, (C i k : ℚ) * C k j = - if i = j then (Fintype.card H : ℚ) - 1 else 0 := by
  have e := congrFun (congrFun h.orth i) j
  rw [Matrix.mul_apply] at e
  have e2 := congrArg (Int.cast (R := ℚ)) e
  simp only [transpose_apply, h.skew' _ j, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at e2
  push_cast at e2
  simp only [mul_neg, sum_neg_distrib] at e2
  rw [← neg_eq_iff_eq_neg, e2]; split_ifs <;> simp

/-- The remaining vertices. -/
abbrev Rest (d₁ d₂ d₃ : H) : Type _ := {i : H // i ∉ ({d₁, d₂, d₃} : Finset H)}

theorem sum_rest {d₁ d₂ d₃ : H} (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃) (φ : H → ℚ) :
    ∑ i : Rest d₁ d₂ d₃, φ i = ∑ i, φ i - φ d₁ - φ d₂ - φ d₃ := by
  have a := Finset.sum_compl_add_sum ({d₁, d₂, d₃} : Finset H) φ
  have b : ∑ i : Rest d₁ d₂ d₃, φ i = ∑ i ∈ ({d₁, d₂, d₃} : Finset H)ᶜ, φ i :=
    (Finset.sum_subtype _ (by simp) φ).symm
  rw [sum_insert (by simp [h₁₂, h₁₃]), sum_insert (by simp [h₂₃]), sum_singleton] at a
  rw [b]; linarith

theorem removed (h : IsSkewConference C) {d₁ d₂ d₃ : H} (h₁₂ : C d₁ d₂ = -1) (h₁₃ : C d₁ d₃ = 1)
    (h₂₃ : C d₂ d₃ = 1) :
    Removed (Z := Rest d₁ d₂ d₃) (fun i j => (C i j : ℚ)) (fun i => (C i d₁ : ℚ))
      (fun i => (C i d₂ : ℚ)) (fun i => (C i d₃ : ℚ)) (Fintype.card H) := by
  have n₁₂ : d₁ ≠ d₂ := by rintro rfl; simp [h.zero] at h₁₂
  have n₁₃ : d₁ ≠ d₃ := by rintro rfl; simp [h.zero] at h₁₃
  have n₂₃ : d₂ ≠ d₃ := by rintro rfl; simp [h.zero] at h₂₃
  have ne : ∀ i : Rest d₁ d₂ d₃, (i : H) ≠ d₁ ∧ (i : H) ≠ d₂ ∧ (i : H) ≠ d₃ := fun i => by
    simpa using i.2
  have h₂₁ : C d₂ d₁ = 1 := by rw [h.skew', h₁₂]; rfl
  have h₃₁ : C d₃ d₁ = -1 := by rw [h.skew', h₁₃]
  have h₃₂ : C d₃ d₂ = -1 := by rw [h.skew', h₂₃]
  have col : ∀ a b, ∑ k, (C k a : ℚ) * C k b = if a = b then (Fintype.card H : ℚ) - 1 else 0 := by
    intro a b
    rw [← neg_neg (ite _ _ _), ← h.mul', ← sum_neg_distrib]
    exact sum_congr rfl fun k _ => by rw [h.skew' a k]; push_cast; ring
  refine ⟨fun i j => ?_, fun i => h.sq' (ne i).1, fun i => h.sq' (ne i).2.1,
    fun i => h.sq' (ne i).2.2, ?_, fun i j => ?_, fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_, ?_⟩
  · rw [h.skew']; push_cast; rfl
  · have := sum_rest n₁₂ n₁₃ n₂₃ (fun _ => 1)
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this
    rw [this]; ring
  · rw [sum_rest n₁₂ n₁₃ n₂₃ (fun k => (C i k : ℚ) * C k j), h.mul', h.skew' j d₁, h.skew' j d₂,
      h.skew' j d₃]
    simp only [Subtype.ext_iff]; push_cast; ring
  · rw [sum_rest n₁₂ n₁₃ n₂₃ (fun k => (C i k : ℚ) * C k d₁), h.mul', if_neg (ne i).1, h.zero, h₂₁,
      h₃₁]
    push_cast; ring
  · rw [sum_rest n₁₂ n₁₃ n₂₃ (fun k => (C i k : ℚ) * C k d₂), h.mul', if_neg (ne i).2.1, h.zero,
      h₁₂, h₃₂]
    push_cast; ring
  · rw [sum_rest n₁₂ n₁₃ n₂₃ (fun k => (C i k : ℚ) * C k d₃), h.mul', if_neg (ne i).2.2, h.zero,
      h₁₃, h₂₃]
    push_cast; ring
  · rw [sum_rest n₁₂ n₁₃ n₂₃ (fun k => (C k d₁ : ℚ) * C k d₂), col, if_neg n₁₂, h.zero, h.zero,
      h₃₁, h₃₂]
    push_cast; ring
  · rw [sum_rest n₁₂ n₁₃ n₂₃ (fun k => (C k d₁ : ℚ) * C k d₃), col, if_neg n₁₃, h.zero, h.zero,
      h₂₁, h₂₃]
    push_cast; ring
  · rw [sum_rest n₁₂ n₁₃ n₂₃ (fun k => (C k d₂ : ℚ) * C k d₃), col, if_neg n₂₃, h.zero, h.zero,
      h₁₂, h₁₃]
    push_cast; ring

end remove
end TournamentDiamonds
