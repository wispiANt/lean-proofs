module

public import FixedProof.Packets.Slice
public import Mathlib.Analysis.Normed.Field.Lemmas

@[expose] public section

/-!
# Counting permutations by swaps
-/

open Finset
open scoped RealInnerProductSpace

namespace Packets

section
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {d : ℕ}

/-- a swap inside or outside a set does not change it -/
lemma mv_swap (X : Sl Λ d) {p q : Λ} (h : p ∈ X.1 ↔ q ∈ X.1) : mv (Equiv.swap p q) X = X := by
  apply Subtype.ext; ext z
  have := mem_mv (Equiv.swap p q) X (Equiv.swap p q z)
  rw [Equiv.swap_apply_self] at this; rw [this]
  rcases eq_or_ne z p with rfl | hp
  · rw [Equiv.swap_apply_left]; exact h.symm
  rcases eq_or_ne z q with rfl | hq
  · rw [Equiv.swap_apply_right]; exact h
  · rw [Equiv.swap_apply_of_ne_of_ne hp hq]

/-- **Swap count.** Moving the label `z` to other positions shows that `B` is rare. -/
lemma swap_count (X : Sl Λ d) (z : Λ) {S B : Equiv.Perm Λ → Prop} [DecidablePred S] [DecidablePred B]
    (hS : ∀ π p q, (p ∈ X.1 ↔ q ∈ X.1) → S π → S (π * Equiv.swap p q))
    (R G : Equiv.Perm Λ → Finset Λ) {ρ m : ℕ} (hR : ∀ π, (R π).card ≤ ρ)
    (hG : ∀ π, B π → ∀ q ∈ G π, (π⁻¹ z ∈ X.1 ↔ q ∈ X.1) ∧ π⁻¹ z ∈ R (π * Equiv.swap (π⁻¹ z) q)) (hm : ∀ π, B π → m ≤ (G π).card) :
    m * (univ.filter fun π => S π ∧ B π).card ≤ ρ * (univ.filter fun π => S π).card := by
  have h1 : ((univ.filter fun π => S π ∧ B π).sigma fun π => G π).card ≤ ((univ.filter fun π => S π).sigma fun π => R π).card := by
    refine card_le_card_of_injOn (fun a => ⟨a.1 * Equiv.swap (a.1⁻¹ z) a.2, a.1⁻¹ z⟩) (fun a ha => ?_) (fun a ha b hb e => ?_)
    · simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_univ, true_and] at ha ⊢
      have := hG a.1 ha.1.2 a.2 ha.2
      exact ⟨hS _ _ _ this.1 ha.1.1, this.2⟩
    · obtain ⟨π, q⟩ := a; obtain ⟨π', q'⟩ := b
      simp only [Sigma.mk.injEq, heq_eq_eq] at e
      obtain ⟨e1, e2⟩ := e
      have k : ∀ (π : Equiv.Perm Λ) q, (π * Equiv.swap (π⁻¹ z) q)⁻¹ z = q := fun π q => by
        rw [mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      have e3 : q = q' := by rw [← k π q, e1, k]
      subst e3
      rw [e2] at e1
      rw [mul_right_cancel e1]
  rw [card_sigma, card_sigma] at h1
  calc _ = ∑ _π ∈ univ.filter fun π => S π ∧ B π, m := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ π ∈ univ.filter fun π => S π ∧ B π, (G π).card := sum_le_sum fun π hπ => hm π (mem_filter.1 hπ).2.2
    _ ≤ _ := h1
    _ ≤ ∑ _π ∈ univ.filter fun π => S π, ρ := sum_le_sum fun π _ => hR π
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

/-- all sets are met equally often -/
lemma sum_mv (f : Sl Λ d → ℝ) (X : Sl Λ d) :
    ∑ π : Equiv.Perm Λ, f (mv π X) = (Fintype.card (Equiv.Perm Λ) : ℝ) / Fintype.card (Sl Λ d) * ∑ Y, f Y := by
  have h : ∀ Y, ∑ π : Equiv.Perm Λ, f (mv π Y) = ∑ π : Equiv.Perm Λ, f (mv π X) := fun Y => by
    obtain ⟨ρ, hρ⟩ := exists_perm (fun z => decide (z ∈ X.1)) (fun z => decide (z ∈ Y.1)) (by
      have k : ∀ (X : Finset Λ) (i : Bool), (univ.filter fun z => decide (z ∈ X) = i).card = if i then X.card else Fintype.card Λ - X.card := by
        intro X i; cases i
        · simp only [decide_eq_false_iff_not, Bool.false_eq_true, ite_false]
          rw [← card_compl]; congr 1; ext; simp
        · simp
      intro i; rw [k, k, X.2, Y.2])
    have e : mv ρ X = Y := by
      apply Subtype.ext; ext z; obtain ⟨z, rfl⟩ := ρ.surjective z
      rw [mem_mv]; exact (decide_eq_decide.1 (hρ z)).symm
    rw [← e]; simp only [← mv_mul]
    exact Equiv.sum_comp (Equiv.mulRight ρ) fun π => f (mv π X)
  have h2 : ∑ Y, ∑ π : Equiv.Perm Λ, f (mv π Y) = Fintype.card (Equiv.Perm Λ) * ∑ Y, f Y := by
    rw [sum_comm, sum_congr rfl fun π _ => (show ∑ X, f (mv π X) = ∑ X, f X from Equiv.sum_comp (mvE π) f), sum_const, card_univ, nsmul_eq_mul]
  rw [sum_congr rfl fun Y _ => h Y, sum_const, card_univ, nsmul_eq_mul] at h2
  have : (Fintype.card (Sl Λ d) : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos_iff.2 ⟨X⟩).ne'
  rw [div_mul_eq_mul_div, eq_div_iff this, ← h2]; ring

/-- the test functions have values `0, ±1` -/
lemma gf_sq {j : ℕ} (x y : Fin j → Λ) (X : Sl Λ d) : gf x y X ^ 2 = if gf x y X ≠ 0 then 1 else 0 := by
  by_cases h : gf x y X = 0
  · simp [h]
  · rw [ite_eq_left h, gf_apply, ← prod_pow]
    rw [gf_apply, ← ne_eq, prod_ne_zero_iff] at h
    refine prod_eq_one fun l hl => ?_
    have := h l hl
    by_cases a : x l ∈ X.1 <;> by_cases b : y l ∈ X.1 <;> simp [a, b] at this ⊢

/-- **Collection of the events** -/
lemma events {A : Type*} [Fintype A] (sel : A → Sl Λ d) {j : ℕ} (x y : Fin j → Λ) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : Fs Λ d →ₗ[ℝ] F) {ev : Type*} (Ev : Finset ev) (B : ev → Equiv.Perm Λ → Prop) [∀ e, DecidablePred (B e)] {c δ : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ π, (∀ e ∈ Ev, ¬ B e π) → ‖L (Rt π (gf x y))‖ ^ 2 ≤ 0) (h2 : ∀ π, ‖L (Rt π (gf x y))‖ ^ 2 ≤ c * ∑ ω, gf x y (mv π (sel ω)) ^ 2)
    (h3 : ∀ e ∈ Ev, ∀ ω, ((univ.filter fun π => gf x y (mv π (sel ω)) ≠ 0 ∧ B e π).card : ℝ) ≤ δ * (univ.filter fun π => gf x y (mv π (sel ω)) ≠ 0).card) :
    ∑ π : Equiv.Perm Λ, ‖L (Rt π (gf x y))‖ ^ 2 ≤
      c * Fintype.card A * (Ev.card * δ) * ((Fintype.card (Equiv.Perm Λ) : ℝ) / Fintype.card (Sl Λ d)) * ‖(gf x y : Fs Λ d)‖ ^ 2 := by
  have p : ∀ π, ‖L (Rt π (gf x y))‖ ^ 2 ≤ ∑ e ∈ Ev, ∑ ω, c * if gf x y (mv π (sel ω)) ≠ 0 ∧ B e π then 1 else 0 := by
    intro π
    by_cases h : ∀ e ∈ Ev, ¬ B e π
    · exact (h1 π h).trans (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg hc (by split_ifs <;> norm_num))
    · push Not at h; obtain ⟨e, he, hB⟩ := h
      refine (h2 π).trans ?_
      rw [mul_sum]
      refine le_trans (le_of_eq (sum_congr rfl fun ω _ => ?_)) (single_le_sum (f := fun e => ∑ ω, c * if gf x y (mv π (sel ω)) ≠ 0 ∧ B e π then 1 else 0)
        (fun _ _ => sum_nonneg fun _ _ => mul_nonneg hc (by split_ifs <;> norm_num)) he)
      rw [gf_sq]; simp only [hB, and_true]
  refine (sum_le_sum fun π _ => p π).trans ?_
  rw [sum_comm]
  have q : ∀ e ∈ Ev, ∑ π : Equiv.Perm Λ, ∑ ω, c * (if gf x y (mv π (sel ω)) ≠ 0 ∧ B e π then (1 : ℝ) else 0) ≤
      c * Fintype.card A * δ * ((Fintype.card (Equiv.Perm Λ) : ℝ) / Fintype.card (Sl Λ d)) * ‖(gf x y : Fs Λ d)‖ ^ 2 := by
    intro e he
    rw [sum_comm]
    have s : ∀ ω, ∑ π : Equiv.Perm Λ, c * (if gf x y (mv π (sel ω)) ≠ 0 ∧ B e π then (1 : ℝ) else 0) ≤
        c * (δ * ((Fintype.card (Equiv.Perm Λ) : ℝ) / Fintype.card (Sl Λ d) * ‖(gf x y : Fs Λ d)‖ ^ 2)) := fun ω => by
      rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, norm_eq, ← sum_mv (fun X => gf x y X ^ 2) (sel ω)]
      refine mul_le_mul_of_nonneg_left ((h3 e he ω).trans (le_of_eq ?_)) hc
      congr 1; simp only [gf_sq]; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    refine (sum_le_sum fun ω _ => s ω).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]; ring
  refine (sum_le_sum q).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul]; ring

end
end Packets
