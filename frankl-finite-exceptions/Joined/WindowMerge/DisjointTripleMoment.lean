module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

variable {α : Type*} [DecidableEq α]

private theorem alternating_intersection_sum (U S T : Finset α) (hS : S ⊆ U) :
    (∑ R ∈ U.powerset, if R ⊆ S ∧ R ⊆ T then (-1:ℝ)^R.card else 0) =
      if Disjoint S T then 1 else 0 := by
  have hi : (S ∩ T).powerset ⊆ U.powerset :=
    Finset.powerset_mono.mpr (Finset.inter_subset_left.trans hS)
  rw [← Finset.sum_subset hi]
  · have he : (∑ R ∈ (S ∩ T).powerset, (if R ⊆ S ∧ R ⊆ T then (-1:ℝ)^R.card else 0)) =
        ∑ R ∈ (S ∩ T).powerset, (-1:ℝ)^R.card := by
      refine Finset.sum_congr rfl fun R hR => ?_
      rw [Finset.mem_powerset] at hR
      exact ite_eq_left ⟨hR.trans Finset.inter_subset_left,hR.trans Finset.inter_subset_right⟩
    rw [he]
    simp only [Finset.disjoint_iff_inter_eq_empty]
    by_cases h : S ∩ T = ∅
    · simp [h]
    · have hne : (S ∩ T).Nonempty := Finset.nonempty_iff_ne_empty.mpr h
      have hz := Finset.sum_powerset_neg_one_pow_card_of_nonempty hne
      rw [ite_eq_right h]
      exact_mod_cast hz
  · intro R _ hR
    rw [ite_eq_right]
    intro h
    exact hR (Finset.mem_powerset.mpr (Finset.subset_inter h.1 h.2))

def supersetKernelSum (H : Finset (Finset α)) (f : Finset α → ℝ) (R : Finset α) : ℝ :=
  ∑ S ∈ H, if R ⊆ S then f S else 0

/-- Inclusion and exclusion expresses the disjoint-set sum as an
alternating sum of squares of the sums over supersets. -/
theorem disjoint_kernel_alternating_square (U : Finset α) (H : Finset (Finset α))
    (hH : ∀ S ∈ H, S ⊆ U) (f : Finset α → ℝ) :
    (∑ S ∈ H, ∑ T ∈ H, if Disjoint S T then f S*f T else 0) =
      ∑ R ∈ U.powerset, (-1:ℝ)^R.card*(supersetKernelSum H f R)^2 := by
  let A (R S T : Finset α) :=
    (if R ⊆ S ∧ R ⊆ T then (-1:ℝ)^R.card else 0)*f S*f T
  have ho (S T : Finset α) (hs : S ∈ H) : (∑ R ∈ U.powerset, A R S T) =
      if Disjoint S T then f S*f T else 0 := by
    simp only [A,← Finset.sum_mul,alternating_intersection_sum U S T (hH S hs)]
    split <;> simp
  have he : (∑ S ∈ H, ∑ T ∈ H, if Disjoint S T then f S*f T else 0) =
      ∑ S ∈ H, ∑ T ∈ H, ∑ R ∈ U.powerset, A R S T := by
    exact Finset.sum_congr rfl fun S hs => Finset.sum_congr rfl fun T _ => (ho S T hs).symm
  rw [he]
  simp_rw [Finset.sum_comm (s := H) (t := U.powerset)]
  refine Finset.sum_congr rfl fun R _ => ?_
  have hpoint (S T : Finset α) : A R S T =
      (-1:ℝ)^R.card*(if R ⊆ S then f S else 0)*(if R ⊆ T then f T else 0) := by
    unfold A
    by_cases hs : R ⊆ S <;> by_cases ht : R ⊆ T <;> simp [hs,ht]
  simp only [hpoint,← Finset.mul_sum,← Finset.sum_mul,supersetKernelSum,pow_two]
  ring

/-- For centered kernels on triples, only the pair-superset squares
can give a positive contribution to the disjoint covariance. -/
theorem disjoint_triple_kernel_upper (U : Finset α) (H : Finset (Finset α))
    (hH : ∀ S ∈ H, S ⊆ U ∧ S.card = 3) (f : Finset α → ℝ)
    (hf : ∑ S ∈ H, f S = 0) :
    (∑ S ∈ H, ∑ T ∈ H, if Disjoint S T then f S*f T else 0) ≤
      ∑ R ∈ U.powersetCard 2, (supersetKernelSum H f R)^2 := by
  rw [disjoint_kernel_alternating_square U H (fun S hS => (hH S hS).1)]
  have he : (∑ R ∈ U.powersetCard 2, (supersetKernelSum H f R)^2) =
      ∑ R ∈ U.powerset, if R.card = 2 then (supersetKernelSum H f R)^2 else 0 := by
    rw [← Finset.sum_filter,Finset.powersetCard_eq_filter]
  rw [he]
  refine Finset.sum_le_sum fun R _ => ?_
  by_cases hr : R.card ≤ 3
  · have hcases : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 ∨ R.card = 3 := by omega
    rcases hcases with h | h | h | h
    · rw [Finset.card_eq_zero.mp h]
      simp only [Finset.card_empty,show (0:ℕ) ≠ 2 by decide,ite_false,pow_zero,one_mul,
        supersetKernelSum,Finset.empty_subset,ite_true,hf,zero_pow two_ne_zero,le_refl]
    · simp only [h,pow_one,show (1:ℕ) ≠ 2 by decide,ite_false,neg_one_mul]
      exact neg_nonpos.mpr (sq_nonneg _)
    · simp [h]
    · simp only [h,show (3:ℕ) ≠ 2 by decide,ite_false,show (-1:ℝ)^3 = -1 by norm_num,neg_one_mul]
      exact neg_nonpos.mpr (sq_nonneg _)
  · have hz : supersetKernelSum H f R = 0 := by
      apply Finset.sum_eq_zero
      intro S hS
      have h : ¬R ⊆ S := by
        intro h
        have hh := Finset.card_le_card h
        rw [(hH S hS).2] at hh
        exact hr hh
      exact ite_eq_right h
    simp only [hz,zero_pow two_ne_zero,mul_zero]
    split <;> exact le_rfl

theorem disjoint_triple_covariance_numerator (U : Finset α) (H : Finset (Finset α))
    (hH : ∀ S ∈ H, S ⊆ U ∧ S.card = 3) (f : Finset α → ℝ) (hf : ∑ S ∈ H, f S = 0) :
    (∑ S ∈ H, ∑ T ∈ H, if Disjoint S T then f S*f T else 0) ≤
      (3*(U.card-2):ℝ)*(∑ S ∈ H, (f S)^2) := by
  refine (disjoint_triple_kernel_upper U H hH f hf).trans ?_
  have hpoint (R : Finset α) (hR : R ∈ U.powersetCard 2) :
      (supersetKernelSum H f R)^2 ≤
        ((U.card : ℝ)-2)*(∑ S ∈ H, if R ⊆ S then (f S)^2 else 0) := by
    let T := H.filter (fun S => R ⊆ S)
    have hT : T ⊆ (U.powersetCard 3).filter (fun S => R ⊆ S) := by
      intro S hs
      obtain ⟨hS,hRS⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr (hH S hS),hRS⟩
    obtain ⟨hRU,hRc⟩ := Finset.mem_powersetCard.mp hR
    have hc : T.card ≤ U.card-2 := by
      refine (Finset.card_le_card hT).trans_eq ?_
      rw [Finset.card_filter_powersetCard_subset R U 3 hRU (by omega),hRc]
      simp
    have hcast : (T.card:ℝ) ≤ (U.card:ℝ)-2 := by
      have hU : 2 ≤ U.card := hRc ▸ Finset.card_le_card hRU
      exact_mod_cast hc
    have hcs : (∑ S ∈ T, f S)^2 ≤ (T.card:ℝ)*(∑ S ∈ T, (f S)^2) := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) T (fun _ => 1) f
    simp only [supersetKernelSum,← Finset.sum_filter]
    exact hcs.trans (mul_le_mul_of_nonneg_right hcast (Finset.sum_nonneg fun S _ => sq_nonneg (f S)))
  refine (Finset.sum_le_sum fun R hR => hpoint R hR).trans_eq ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  have he (S : Finset α) (hS : S ∈ H) :
      (∑ R ∈ U.powersetCard 2, if R ⊆ S then (f S)^2 else 0) = 3*(f S)^2 := by
    have h : (U.powersetCard 2).filter (fun R => R ⊆ S) = S.powersetCard 2 := by
      ext R
      simp only [Finset.mem_filter,Finset.mem_powersetCard]
      exact ⟨fun hr => ⟨hr.2,hr.1.2⟩,fun hr => ⟨⟨hr.1.trans (hH S hS).1,hr.2⟩,hr.1⟩⟩
    rw [← Finset.sum_filter,h,Finset.sum_const,Finset.card_powersetCard,(hH S hS).2]
    norm_num [Nat.choose,nsmul_eq_mul]
  rw [Finset.sum_congr rfl he,← Finset.mul_sum]
  ring

/-- Normalize the disjoint triple covariance with its exact counting
denominator. This is the sampling variance input for the cubic merge
coefficient. -/
theorem disjoint_triple_covariance_bound (U : Finset α) (f : Finset α → ℝ)
    (hU : 6 ≤ U.card) (hf : ∑ S ∈ U.powersetCard 3, f S = 0) :
    let H := U.powersetCard 3
    let D := (U.card-3).choose 3
    (∑ S ∈ H, ∑ T ∈ H, if Disjoint S T then f S*f T else 0) / ((H.card:ℝ)*D) ≤
      ((3*((U.card:ℝ)-2))/(D:ℝ))*((∑ S ∈ H, (f S)^2)/(H.card:ℝ)) := by
  let H := U.powersetCard 3
  let D := (U.card-3).choose 3
  have hh : 0 < H.card := by
    rw [show H.card = U.card.choose 3 from Finset.card_powersetCard 3 U]
    exact Nat.choose_pos (by omega)
  have hd : 0 < D := by change 0 < (U.card-3).choose 3; exact Nat.choose_pos (by omega)
  have hhr : 0 < (H.card:ℝ) := by exact_mod_cast hh
  have hdr : 0 < (D:ℝ) := by exact_mod_cast hd
  have h := disjoint_triple_covariance_numerator U H
    (fun S hS => Finset.mem_powersetCard.mp hS) f hf
  refine (div_le_div_of_nonneg_right h (mul_nonneg hhr.le hdr.le)).trans_eq ?_
  change (3*((U.card:ℝ)-2))*(∑ S ∈ H, (f S)^2)/((H.card:ℝ)*D) =
    ((3*((U.card:ℝ)-2))/(D:ℝ))*((∑ S ∈ H, (f S)^2)/(H.card:ℝ))
  field_simp
  <;> ring

theorem disjoint_triple_partner_count (U S : Finset α) (hS : S ⊆ U) (hSc : S.card = 3) :
    ((U.powersetCard 3).filter (Disjoint S)).card = (U.card-3).choose 3 := by
  have he : (U.powersetCard 3).filter (Disjoint S) = (U \ S).powersetCard 3 := by
    ext T
    simp only [Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_sdiff]
    tauto
  rw [he,Finset.card_powersetCard,Finset.card_sdiff_of_subset hS,hSc]

end
end WindowMerge
