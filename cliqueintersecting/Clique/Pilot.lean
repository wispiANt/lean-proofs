module
public import Clique.Base
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section
noncomputable section
open Finset
namespace Clique
variable {E : Type} [DecidableEq E]

lemma chi_comm (S T : Finset E) : chi S T = chi T S := by
  unfold chi
  rw [inter_comm]

lemma chi_insert (S T : Finset E) (x : E) (hx : x ∉ T) :
    chi S (insert x T) = (if x ∈ S then (-1 : ℝ) else 1) * chi S T := by
  unfold chi
  by_cases h : x ∈ S
  · rw [ite_eq_left h, show S ∩ insert x T = insert x (S ∩ T) by ext; grind,
        card_insert_of_notMem (by simp [hx]), pow_succ, mul_comm]
  · rw [ite_eq_right h, show S ∩ insert x T = S ∩ T by ext; grind, one_mul]

lemma ortho (X S T : Finset E) :
    ∑ R ∈ X.powerset, chi S R * chi T R =
      if S ∩ X = T ∩ X then (2 : ℝ)^X.card else 0 := by
  induction X using Finset.induction_on with
  | empty => simp [chi]
  | @insert x X hx ih =>
    rw [sum_powerset_insert hx]
    have h : S ∩ insert x X = T ∩ insert x X ↔
        (x ∈ S ↔ x ∈ T) ∧ S ∩ X = T ∩ X := by
      simp only [Finset.ext_iff, mem_inter, mem_insert]
      grind
    rw [show (∑ R ∈ X.powerset, chi S (insert x R) * chi T (insert x R)) =
      (if x ∈ S then (-1 : ℝ) else 1) * (if x ∈ T then (-1 : ℝ) else 1) *
        ∑ R ∈ X.powerset, chi S R * chi T R by
          rw [mul_sum]
          refine sum_congr rfl fun R hr => ?_
          have hn : x ∉ R := fun hh => hx (mem_powerset.mp hr hh)
          rw [chi_insert S R x hn, chi_insert T R x hn]; ring,
      ih, card_insert_of_notMem hx, pow_succ, if_congr h rfl rfl]
    split_ifs <;> first | ring1 | grind

lemma fiber [Fintype E] (C S R : Finset E) :
    ∑ T ∈ (univ \ C).powerset, chi S T * chi R T =
      if S \ C = R \ C then (2 : ℝ)^((univ \ C).card) else 0 := by
  rw [ortho, show ∀ X : Finset E, X ∩ (univ \ C) = X \ C by intro X; ext; simp,
    show R ∩ (univ \ C) = R \ C by ext; simp]

lemma overwrite {n a : ℕ} (ha : 0 < a) (i j : Fin n) (hne : j ≠ i)
    (f : (Fin n → Fin a) → ℝ) :
    avg (fun c => if c i = c j then f c else 0) =
      (1 / (a : ℝ)) * avg (fun c => f (Function.update c i (c j))) := by
  let swap : ((Fin n → Fin a) × Fin a) → ((Fin n → Fin a) × Fin a) :=
    fun p => (Function.update p.1 i p.2, p.1 i)
  have hi : Function.Involutive swap := by
    rintro ⟨c,b⟩
    simp [swap]
  have h := Equiv.sum_comp (hi.toPerm swap) (fun p => if p.1 i = p.1 j then f p.1 else 0)
  simp only [Fintype.sum_prod_type, Function.Involutive.coe_toPerm, swap,
    Function.update_self, Function.update_of_ne hne, sum_ite_eq', mem_univ, ite_true,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at h
  unfold avg
  rw [h]
  have h0 : (a : ℝ) ≠ 0 := by positivity
  rw [← mul_div_assoc, ← mul_assoc, one_div, inv_mul_cancel₀ h0, one_mul]
end Clique
