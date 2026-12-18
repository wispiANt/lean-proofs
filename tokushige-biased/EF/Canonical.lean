module

public import EF.Compression
public import EF.Balance
public import EF.Weight
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

open Finset
namespace EF
variable {r n t l : ℕ} {F : Fin r → Family n}

theorem balance_score (hr : 0 < r) (hl : l ≤ n-t) (a : Fin r → ℕ)
    (hs : (∑ i, a i) = n-t-l) :
    (∏ i, 2^l * volume (n-l) (a i)) ≤ M r n t ∧
    ((∏ i, 2^l * volume (n-l) (a i)) = M r n t →
      Balanced (n-t-l) a ∧ score (1 : ℕ) r n t l = M r n t) := by
  obtain ⟨b,hb,hle,he⟩ := balanced_domination hr a (show ∑ i, a i ≤ n-l by omega)
  rw [hs] at hb he
  have hval : (2:ℕ)^(l*r) * (∏ i, volume (n-l) (b i)) = score (1 : ℕ) r n t l := by
    rw [hb.prod hr (volume (n-l)), ← mul_assoc,Nat.mul_comm l r]
    rfl
  have hbnd : score (1 : ℕ) r n t l ≤ M r n t :=
    le_sup (f := score (1 : ℕ) r n t) (mem_range.mpr (Nat.lt_succ_iff.mpr hl))
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul]
  have h1 := Nat.mul_le_mul_left (2^(l*r)) hle
  refine ⟨h1.trans (hval.trans_le hbnd), fun eq => ?_⟩
  have h2 := le_antisymm h1 (hval.trans_le (hbnd.trans eq.ge))
  exact ⟨he (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h2),
    hval.symm.trans (h2.symm.trans eq)⟩

/-- The part of the upper bound and rigidity following a common-block cover.
There is no balance assumption on the covering balls. -/
theorem covered (hr : 0 < r) (hl : l ≤ n-t) {C : PointSet n} (hc : C.card = n-l)
    (a : Fin r → ℕ) (hs : (∑ i, a i) = n-t-l)
    (hsub : ∀ i, dual (F i) ⊆ ball C (a i)) :
    (∏ i, (F i).card) ≤ M r n t ∧
    ((∏ i, (F i).card) = M r n t → score (1 : ℕ) r n t l = M r n t ∧ Block t l F) := by
  have count (i) : (ball C (a i)).card = 2^l * volume (n-l) (a i) := by
    rw [← weight_one,weight_ball,hc,Nat.sub_sub_self (show l ≤ n by omega)]
    rfl
  have ub (i) (_ : i ∈ univ) : (F i).card ≤ (ball C (a i)).card := by
    simpa using card_le_card (hsub i)
  have hle := prod_le_prod ub
  have h := balance_score hr hl a hs
  simp_rw [← count] at h
  refine ⟨hle.trans h.1,fun eq => ?_⟩
  have he := le_antisymm h.1 (eq.ge.trans hle)
  obtain ⟨ba,sc⟩ := h.2 he
  refine ⟨sc,C,hc,a,ba,fun i => ?_⟩
  have hp : 0 < ∏ j, (F j).card := by
    rw [eq,← he]
    apply prod_pos
    intro j _
    rw [count]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (volume_pos _ _)
  have ep : dual (F i) = ball C (a i) := by
    apply eq_of_subset_of_card_le (hsub i)
    rw [card_dual]
    by_contra! hlt
    have pos (j) (hj : j ∈ univ) := Nat.pos_of_ne_zero (prod_ne_zero_iff.mp hp.ne' j hj)
    exact (prod_lt_prod₀ pos ub ⟨i,mem_univ _,hlt⟩).ne (eq.trans he.symm)
  rw [← dual_dual (F i),ep,← dual_omissions,dual_dual]

theorem vc_of_product (hp : ProductTheorem) : VCTheorem := by
  intro r n u hr hu
  refine ⟨?_,vc_attainment (by omega) hu.le⟩
  intro F hv
  obtain ⟨G,hg,hc⟩ := vc_reduction hv
  have hcros : Cross (n-u) (fun i => dual (G i)) := by
    rw [cross_iff (Nat.sub_le _ _)]
    simpa [Nat.sub_sub_self hu.le] using hg
  simpa [hc] using ((hp r n (n-u) hr (by omega) (Nat.sub_le _ _)).2 _ hcros).1
end EF
