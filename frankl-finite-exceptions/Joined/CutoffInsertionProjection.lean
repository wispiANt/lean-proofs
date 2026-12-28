module

public import Joined.ChainExchange
public import Joined.InsertionCoefficient

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

noncomputable def centeredMembership {n : ℕ} (P : Row n) (x : Fin n) (y : Fin n) : ℝ :=
  if y ∈ P then (if y = x then 1 else 0)-1/(P.card : ℝ) else 0

theorem centered_membership_sum {n : ℕ} (P : Row n) (x : Fin n) (hx : x ∈ P) :
    ∑ y ∈ P, centeredMembership P x y = 0 := by
  classical
  unfold centeredMembership
  rw [sum_congr rfl (fun y hy => if_pos hy),sum_sub_distrib,sum_ite_eq',if_pos hx,sum_const,nsmul_eq_mul]
  have hp : (P.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨x,hx⟩).ne'
  field_simp
  ring

theorem centered_membership_sum_disjoint {n : ℕ} (P Q : Row n) (x : Fin n) (hPQ : Disjoint Q P) :
    ∑ y ∈ Q, centeredMembership P x y = 0 := by
  classical
  exact sum_eq_zero fun y hy => if_neg fun he => disjoint_left.mp hPQ hy he

theorem centered_membership_score {n : ℕ} (P X : Row n) (x : Fin n) (hx : x ∈ P) :
    score (centeredMembership P x) X =
      (if x ∈ X then 1 else 0)-((X ∩ P).card : ℝ)/P.card := by
  classical
  unfold score centeredMembership
  rw [← sum_filter,filter_mem_eq_inter,sum_sub_distrib,sum_ite_eq',sum_const,nsmul_eq_mul]
  simp only [mem_inter,hx,and_true]
  ring

set_option maxHeartbeats 800000 in
open Classical in
theorem cutoff_coefficient_from_insertion {a : Parameters} {b : Split a} {Ω : Type*} {m k : ℕ}
    [Fintype Ω] [Nonempty Ω] (P : Row a.n) (x : Fin a.n) (hx : x ∈ P) (hP : P.card = m)
    (hPC : P = initialSegment a.n b.m ∨ P = (initialSegment a.n b.m)ᶜ)
    (hk : 0 < k) (hkm : k < m)
    (M : ℕ) (f : ℤ → Test a.n) (μ : ℝ) (c : Fin a.n → ℝ)
    (hProj : CutoffProjection b M f μ c)
    (e : Fin m × Ω ≃ ChainOrders b)
    (hSize : ∀ o : ChainOrders b, (((chainOfOrders o).row 0) ∩ P).card = k)
    (hPresence : ∀ p o, x ∈ (chainOfOrders (e (p,o))).row 0 ↔ p.val < k)
    (low high : ℝ)
    (hT : ∀ (p q : Fin m) (o : Ω), p.val < k → k ≤ q.val →
      let A := meanCutoff M f (chainOfOrders (e (p,o)))
      let B := meanCutoff M f (chainOfOrders (e (q,o)))
      low ≤ A-B ∧ A-B ≤ high)
    (hZ : ∀ (p q : Fin m), p.val < k → k ≤ q.val →
      (∑ o, (score c ((chainOfOrders (e (p,o))).row 0) - score c ((chainOfOrders (e (q,o))).row 0))) =
      (Fintype.card Ω : ℝ)*(m/((m : ℝ)-1))*c x) :
    low ≤ (m/((m : ℝ)-1))*c x ∧ (m/((m : ℝ)-1))*c x ≤ high := by
  classical
  let inside := initialSegment a.n b.m
  let d := centeredMembership P x
  have hCent : CenteredOnParts b d := by
    change (∑ y ∈ inside, d y) = 0 ∧ (∑ y ∈ insideᶜ, d y) = 0
    rcases hPC with he | he
    · have he' : P = inside := he
      exact ⟨by rw [← he']; exact centered_membership_sum P x hx,
        centered_membership_sum_disjoint P insideᶜ x (by rw [he']; exact disjoint_compl_left)⟩
    · have he' : P = insideᶜ := he
      exact ⟨centered_membership_sum_disjoint P inside x (by rw [he']; exact disjoint_compl_right),
        by rw [← he']; exact centered_membership_sum P x hx⟩
  let R (o : ChainOrders b) := meanCutoff M f (chainOfOrders o)-μ-score c ((chainOfOrders o).row 0)
  have hSum : (∑ o, R o) = 0 := by
    have H := hProj.2.1
    change (∑ o, R o) / ((univ : Finset (ChainOrders b)).card : ℝ) = 0 at H
    exact (div_eq_zero_iff.mp H).resolve_right (by simpa using Fintype.card_ne_zero (α := ChainOrders b))
  have hOr : (∑ o, R o * score d ((chainOfOrders o).row 0)) = 0 := by
    have H := hProj.2.2 d hCent
    change (∑ o, R o * score d ((chainOfOrders o).row 0)) / ((univ : Finset (ChainOrders b)).card : ℝ) = 0 at H
    exact (div_eq_zero_iff.mp H).resolve_right (by simpa using Fintype.card_ne_zero (α := ChainOrders b))
  have hBit : (∑ o, if x ∈ (chainOfOrders o).row 0 then R o else 0) = 0 := by
    have he (o : ChainOrders b) :
        R o * score d ((chainOfOrders o).row 0) =
          (if x ∈ (chainOfOrders o).row 0 then R o else 0) - (k : ℝ)/m*R o := by
      rw [centered_membership_score P _ x hx,hSize o,hP]
      split_ifs <;> ring
    simp_rw [he,sum_sub_distrib,← mul_sum,hSum,mul_zero,sub_zero] at hOr
    exact hOr
  let early : Finset (Fin m) := univ.filter (fun p => p.val < k)
  have hA : early.Nonempty := ⟨⟨0,by omega⟩,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  have hB : earlyᶜ.Nonempty := by
    refine ⟨⟨k,hkm⟩,?_⟩
    simp [early]
  have hSum' : (∑ p : Fin m, ∑ o : Ω, R (e (p,o))) = 0 := by
    rw [← Fintype.sum_prod_type (fun z => R (e z)),Equiv.sum_comp]
    exact hSum
  have hBit' : (∑ p ∈ early, ∑ o : Ω, R (e (p,o))) = 0 := by
    have H := Equiv.sum_comp e (fun o => if x ∈ (chainOfOrders o).row 0 then R o else 0)
    rw [hBit,Fintype.sum_prod_type] at H
    have hPos (p : Fin m) : (∑ o : Ω, if x ∈ (chainOfOrders (e (p,o))).row 0
        then R (e (p,o)) else 0) = if p.val < k then (∑ o : Ω, R (e (p,o))) else 0 := by
      by_cases hp : p.val < k <;> simp [hPresence,hp]
    simp_rw [hPos,← sum_filter] at H
    exact H
  let T (p : Fin m) (o : Ω) := meanCutoff M f (chainOfOrders (e (p,o)))
  let Z (p : Fin m) (o : Ω) := score c ((chainOfOrders (e (p,o))).row 0)
  have h₀ : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  exact insertion_coefficient_gap early hA hB univ_nonempty T Z μ (c x) (m/((m : ℝ)-1)) low high
    (by positivity) hSum' hBit'
    (fun p hp q hq o => hT p q o (mem_filter.mp hp).2
      (Nat.le_of_not_gt fun h => (mem_compl.mp hq) (mem_filter.mpr ⟨mem_univ _,h⟩)))
    (fun p hp q hq => hZ p q (mem_filter.mp hp).2
      (Nat.le_of_not_gt fun h => (mem_compl.mp hq) (mem_filter.mpr ⟨mem_univ _,h⟩)))

end WindowRanks
