module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic

@[expose] public section

/-! Exchange of the labels at two marked positions between two independent uniform
arrangements. This replaces the boxes in the proof of 16.1. -/

namespace WindowHomogeneous

open Finset
open scoped BigOperators

section Move
variable {L : Type*} [DecidableEq L]

/-- A permutation that takes `a` to `a'` and `b` to `b'` and moves only these labels. -/
def pairMove (a b a' b' : L) : Equiv.Perm L :=
  (Equiv.swap a a').trans (Equiv.swap (Equiv.swap a a' b) b')

variable {a b a' b' : L}

theorem pairMove_fst (h : a ≠ b) (h' : a' ≠ b') : pairMove a b a' b' a = a' := by
  unfold pairMove
  rw [Equiv.trans_apply,Equiv.swap_apply_left]
  refine Equiv.swap_apply_of_ne_of_ne (fun he => h ?_) h'
  have := congrArg (Equiv.swap a a') he
  rwa [Equiv.swap_apply_right,Equiv.swap_apply_self] at this

theorem pairMove_snd : pairMove a b a' b' b = b' := by
  unfold pairMove
  rw [Equiv.trans_apply,Equiv.swap_apply_left]

theorem pairMove_symm : (pairMove a b a' b').symm = pairMove a' b' a b := by
  unfold pairMove
  ext x
  simp only [Equiv.symm_trans_apply,Equiv.symm_swap,Equiv.trans_apply]
  rw [Equiv.swap_comm a' a]
  have h := Equiv.swap_apply_apply (Equiv.swap a a') (Equiv.swap a a' b) b'
  have h₂ := congrArg (fun e : Equiv.Perm L => e (Equiv.swap a a' x)) h
  simp only [Equiv.swap_apply_self,Equiv.Perm.mul_apply,Equiv.swap_inv] at h₂
  rw [Equiv.swap_comm (Equiv.swap a a' b') b,h₂]

theorem pairMove_of_ne {x : L} (h₁ : x ≠ a) (h₂ : x ≠ b) (h₃ : x ≠ a') (h₄ : x ≠ b') :
    pairMove a b a' b' x = x := by
  unfold pairMove
  rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne h₁ h₃]
  refine Equiv.swap_apply_of_ne_of_ne (fun he => h₂ ?_) h₄
  have := congrArg (Equiv.swap a a') he
  rwa [Equiv.swap_apply_self,Equiv.swap_apply_of_ne_of_ne h₁ h₃] at this

end Move

section Arrange
variable {Q L : Type*} [Fintype Q] [Fintype L] [DecidableEq Q] [DecidableEq L]

/-- The move for the labels which `p` and `p'` have at the positions `e₁`, `e₂`. -/
def move (e₁ e₂ : Q) (p p' : Q ≃ L) : Equiv.Perm L := pairMove (p e₁) (p e₂) (p' e₁) (p' e₂)

variable {e₁ e₂ : Q}

theorem move_fst (h : e₁ ≠ e₂) (p p' : Q ≃ L) : move e₁ e₂ p p' (p e₁) = p' e₁ :=
  pairMove_fst (p.injective.ne h) (p'.injective.ne h)

theorem move_snd (p p' : Q ≃ L) : move e₁ e₂ p p' (p e₂) = p' e₂ := pairMove_snd

/-- The exchange of the two pairs is an involution on pairs of arrangements. -/
def exchange (h : e₁ ≠ e₂) : (Q ≃ L) × (Q ≃ L) ≃ (Q ≃ L) × (Q ≃ L) :=
  Function.Involutive.toPerm
    (fun z => (z.1.trans (move e₁ e₂ z.1 z.2),z.2.trans (move e₁ e₂ z.1 z.2).symm)) (by
      rintro ⟨p,p'⟩
      have h₁ : move e₁ e₂ (p.trans (move e₁ e₂ p p')) (p'.trans (move e₁ e₂ p p').symm) =
          (move e₁ e₂ p p').symm := by
        have ha := move_fst h p p'
        have hb := move_snd (e₁ := e₁) (e₂ := e₂) p p'
        have hc := pairMove_symm (a := p e₁) (b := p e₂) (a' := p' e₁) (b' := p' e₂)
        have ha' : (move e₁ e₂ p p').symm (p' e₁) = p e₁ := by
          rw [← ha,Equiv.symm_apply_apply]
        have hb' : (move e₁ e₂ p p').symm (p' e₂) = p e₂ := by
          rw [← hb,Equiv.symm_apply_apply]
        change pairMove (move e₁ e₂ p p' (p e₁)) (move e₁ e₂ p p' (p e₂))
          ((move e₁ e₂ p p').symm (p' e₁)) ((move e₁ e₂ p p').symm (p' e₂)) = _
        rw [ha,hb,ha',hb']
        exact hc.symm
      ext x <;> simp [h₁])

/-- A function of the labels at `e₁`, `e₂` is decoupled from `F` by the exchange. -/
theorem sum_exchange (h : e₁ ≠ e₂) (q : L → L → ℝ) (F : (Q ≃ L) → ℝ) :
    (∑ p : Q ≃ L, ∑ _p' : Q ≃ L, q (p e₁) (p e₂)*F p) =
      ∑ p : Q ≃ L, ∑ p' : Q ≃ L, q (p' e₁) (p' e₂)*F (p.trans (move e₁ e₂ p p')) := by
  have h₁ : (∑ p : Q ≃ L, ∑ _p' : Q ≃ L, q (p e₁) (p e₂)*F p) =
      ∑ z : (Q ≃ L) × (Q ≃ L), q (z.1 e₁) (z.1 e₂)*F z.1 :=
    (Fintype.sum_prod_type fun z : (Q ≃ L) × (Q ≃ L) => q (z.1 e₁) (z.1 e₂)*F z.1).symm
  have h₂ : (∑ p : Q ≃ L, ∑ p' : Q ≃ L,
      q (p' e₁) (p' e₂)*F (p.trans (move e₁ e₂ p p'))) = ∑ z : (Q ≃ L) × (Q ≃ L),
      q (z.2 e₁) (z.2 e₂)*F (z.1.trans (move e₁ e₂ z.1 z.2)) :=
    (Fintype.sum_prod_type fun z : (Q ≃ L) × (Q ≃ L) =>
      q (z.2 e₁) (z.2 e₂)*F (z.1.trans (move e₁ e₂ z.1 z.2))).symm
  rw [h₁,h₂,← (exchange h).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  have h₁ : ((exchange h) z).1 = z.1.trans (move e₁ e₂ z.1 z.2) := rfl
  rw [h₁,Equiv.trans_apply,Equiv.trans_apply,move_fst h,move_snd]

/-- How many of the two labels `p' e₁`, `p' e₂` lie at the position `t` of `p`. -/
def touch (e₁ e₂ : Q) (p p' : Q ≃ L) (t : Q) : ℝ :=
  (if p t = p' e₁ then 1 else 0)+(if p t = p' e₂ then 1 else 0)

theorem touch_nonneg (p p' : Q ≃ L) (t : Q) : 0 ≤ touch e₁ e₂ p p' t := by
  unfold touch; split_ifs <;> norm_num

theorem move_score (v : L → ℝ) {τ : ℝ} (hv : ∀ x, |v x| ≤ τ) (p p' : Q ≃ L) {t : Q}
    (h₁ : t ≠ e₁) (h₂ : t ≠ e₂) :
    |v (move e₁ e₂ p p' (p t))-v (p t)| ≤ 2*τ*touch e₁ e₂ p p' t := by
  have hτ : 0 ≤ τ := (abs_nonneg _).trans (hv (p t))
  by_cases h : p t = p' e₁ ∨ p t = p' e₂
  · have ht : 1 ≤ touch e₁ e₂ p p' t := by
      unfold touch
      rcases h with h | h
      · rw [ite_eq_left h]; split_ifs <;> norm_num
      · rw [ite_eq_left h]; split_ifs <;> norm_num
    calc _ ≤ |v (move e₁ e₂ p p' (p t))|+|v (p t)| := abs_sub _ _
      _ ≤ 2*τ := by linarith [hv (move e₁ e₂ p p' (p t)),hv (p t)]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) ht
  · rw [not_or] at h
    have : move e₁ e₂ p p' (p t) = p t :=
      pairMove_of_ne (p.injective.ne h₁) (p.injective.ne h₂) h.1 h.2
    rw [this,sub_self,abs_zero]
    exact mul_nonneg (by positivity) (touch_nonneg _ _ _)

theorem sum_touch_le (p p' : Q ≃ L) (S : Finset Q) : ∑ t ∈ S, touch e₁ e₂ p p' t ≤ 2 := by
  have h (x : L) : (∑ t ∈ S, if p t = x then (1:ℝ) else 0) ≤ 1 := by
    calc _ ≤ ∑ t, if p t = x then (1:ℝ) else 0 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by split_ifs <;> norm_num
      _ = ∑ y, if y = x then (1:ℝ) else 0 := p.sum_comp fun y => if y = x then (1:ℝ) else 0
      _ = 1 := by simp
  unfold touch
  rw [sum_add_distrib]
  linarith [h (p' e₁),h (p' e₂)]

/-- For a fixed label and position the arrangements that match them are a share `1/|L|`. -/
theorem sum_match (x : L) (e : Q) :
    (Fintype.card L : ℝ)*(∑ p : Q ≃ L, if x = p e then (1:ℝ) else 0) =
      Fintype.card (Q ≃ L) := by
  have h (y : L) : (∑ p : Q ≃ L, if y = p e then (1:ℝ) else 0) =
      ∑ p : Q ≃ L, if x = p e then (1:ℝ) else 0 := by
    rw [← (Equiv.equivCongr (Equiv.refl Q) (Equiv.swap x y)).sum_comp]
    refine sum_congr rfl fun p _ => ?_
    have : (y = (Equiv.equivCongr (Equiv.refl Q) (Equiv.swap x y)) p e) ↔ x = p e := by
      simp only [Equiv.equivCongr_apply_apply,Equiv.refl_symm,Equiv.refl_apply]
      rw [eq_comm,Equiv.swap_apply_eq_iff,Equiv.swap_apply_right,eq_comm]
    simp only [this]
  calc _ = ∑ y : L, ∑ p : Q ≃ L, if y = p e then (1:ℝ) else 0 := by
        rw [sum_congr rfl fun y _ => h y,sum_const,card_univ,nsmul_eq_mul]
    _ = ∑ p : Q ≃ L, ∑ y : L, if y = p e then (1:ℝ) else 0 := sum_comm
    _ = _ := by simp

theorem sum_touch_average (p : Q ≃ L) (S : Finset Q) :
    (Fintype.card L : ℝ)*(∑ p' : Q ≃ L, ∑ t ∈ S, touch e₁ e₂ p p' t) =
      2*S.card*Fintype.card (Q ≃ L) := by
  rw [sum_comm,mul_sum]
  have h (t : Q) : (Fintype.card L : ℝ)*(∑ p' : Q ≃ L, touch e₁ e₂ p p' t) =
      2*Fintype.card (Q ≃ L) := by
    unfold touch
    rw [sum_add_distrib,mul_add,sum_match,sum_match]; ring
  rw [sum_congr rfl fun t _ => h t,sum_const,nsmul_eq_mul]; ring

end Arrange
end WindowHomogeneous
