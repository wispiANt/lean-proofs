module

public import FW.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Attainment and exclusion of the five-point tie below the transition. -/
namespace FW
open Finset
variable {n : ℕ} {p : ℝ} {C : Finset (Fin n)}

theorem endpoint : 4*P^2 = P+1 := by
  unfold P
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)]

theorem P_pos : 0 < P := by unfold P; positivity

theorem P_lt_one : P < 1 := by nlinarith [endpoint, P_pos]

theorem mass_star (p : ℝ) (C : Finset (Fin n)) : mass p (star C) = p^C.card := by
  let g := fun i => if i ∈ C then (0 : ℝ) else 1-p
  have h : (∏ i, (p + g i)) = p^C.card := by
    calc
      _ = ∏ i, if i ∈ C then p else 1 := by
        apply prod_congr rfl
        intro i _
        by_cases hi : i ∈ C <;> simp [g, hi]
      _ = _ := by rw [← prod_filter]; simp
  rw [← h, prod_add (fun _ => p) g, powerset_univ]
  unfold mass star
  rw [sum_filter]
  apply sum_congr rfl
  intro X _
  by_cases hx : C ⊆ X
  · rw [ite_eq_left hx, prod_const]
    have hg : (∏ i ∈ univ \ X, g i) = ∏ _i ∈ univ \ X, (1-p) := by
      apply prod_congr rfl
      intro i hi
      exact ite_eq_right (fun h => (mem_sdiff.mp hi).2 (hx h))
    rw [hg, prod_const, card_sdiff_of_subset (subset_univ X)]
    simp
  · obtain ⟨i, hi, hn⟩ := not_subset.mp hx
    rw [ite_eq_right hx, prod_eq_zero (mem_sdiff.mpr ⟨mem_univ i, hn⟩) (show g i = 0 from ite_eq_left hi),
      mul_zero]

private theorem count_erase (hC : C.card = 5) (X : Finset (Fin n)) (v : ℝ) :
    (∑ i ∈ C, if C.erase i ⊆ X then v else 0) =
    (if (C \ X).card ≤ 1 then v else 0) + 4*(if C ⊆ X then v else 0) := by
  by_cases hx : C ⊆ X
  · have ha : ∀ i, C.erase i ⊆ X := fun i => (erase_subset i C).trans hx
    simp [ha, hx, sdiff_eq_empty_iff_subset.mpr hx, hC]
    ring
  obtain ⟨j,hj,hn⟩ := not_subset.mp hx
  have hj' : j ∈ C \ X := mem_sdiff.mpr ⟨hj,hn⟩
  have he : C.erase j ⊆ X ↔ (C \ X).card ≤ 1 := by
    rw [card_le_one]
    constructor
    · intro h a ha b hb
      have eq : ∀ i ∈ C \ X, i = j := by
        intro i hi
        obtain ⟨hi, hni⟩ := mem_sdiff.mp hi
        exact by_contra fun hne => hni (h (mem_erase.mpr ⟨hne,hi⟩))
      exact (eq a ha).trans (eq b hb).symm
    · intro h i hi
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      exact by_contra fun hni => hne (h i (mem_sdiff.mpr ⟨hi,hni⟩) j hj')
  rw [sum_eq_single_of_mem j hj, ite_eq_right hx, mul_zero, add_zero]
  · simp only [he]
  intro i _ hij
  exact ite_eq_right (fun h => hn (h (mem_erase.mpr ⟨Ne.symm hij,hj⟩)))

theorem mass_four (p : ℝ) (hC : C.card = 5) : mass p (four C) = 5*p^4-4*p^5 := by
  have h : (∑ i ∈ C, mass p (star (C.erase i))) = mass p (four C) + 4*mass p (star C) := by
    simp only [mass, star, four, sum_filter, mul_sum, ← sum_add_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun X _ => count_erase hC X _
  have he : (∑ i ∈ C, mass p (star (C.erase i))) = ∑ _i ∈ C, p^4 := by
    apply sum_congr rfl
    intro i hi
    rw [mass_star, card_erase_of_mem hi, hC]
  rw [he, sum_const, hC, mass_star, hC] at h
  norm_num at h
  linarith

theorem four_difference (hC : C.card = 5) (p : ℝ) :
    p^2 - mass p (four C) = p^2*(1-p)*(P-p)*(4*(P+p)-1) := by
  rw [mass_four p hC]
  linear_combination (p^2*(p-1)) * endpoint

theorem mass_four_P (hC : C.card = 5) : mass P (four C) = P^2 := by
  simpa using (sub_eq_zero.mp (show P^2 - mass P (four C) = 0 by
    rw [four_difference hC P, sub_self, mul_zero, zero_mul])).symm

theorem four_lt (hC : C.card = 5) (hp : 0 < p) (hu : p < P) :
    mass p (four C) < p^2 := by
  have h : 0 < 4*(P+p)-1 := by nlinarith [endpoint, P_pos, P_lt_one]
  have h1 := hu.trans P_lt_one
  rw [← sub_pos, four_difference hC]
  positivity

theorem cross_star (hC : C.card = 2) : ThreeWise (star C) := by
  intro X h
  rw [← hC]
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, fun i => (mem_filter.mp (h i)).2 hx⟩

theorem cross_four (hC : C.card = 5) : ThreeWise (four C) := by
  intro X h
  let U := univ.biUnion fun i => C \ X i
  have hU : U.card ≤ 3 := calc
    _ ≤ ∑ i, (C \ X i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin 3, 1 := sum_le_sum fun i _ => (mem_filter.mp (h i)).2
    _ = 3 := by simp
  have hs : C \ U ⊆ univ.filter (fun x => ∀ i, x ∈ X i) := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
    exact by_contra fun hi => hn (mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨hx,hi⟩⟩)
  apply le_trans _ (card_le_card hs)
  have := card_sdiff_add_card_inter C U
  have := card_le_card (inter_subset_right (s₁ := C) (s₂ := U))
  omega

end FW
