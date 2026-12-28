module

public import Mathlib.Tactic
public import Joined.DiscreteSurvivalMoment
public import Joined.IntegerMerger

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

theorem survival_indicator_rpow_bound {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (X : Ω → ℤ) (C : Ω → Prop) [DecidablePred C]
    (μ h s t : ℝ) (hh : 0 < h) (hs : 0 ≤ s) (ht : 0 < t)
    (hw : ∀ x, 0 ≤ w x)
    (hMoment : ∑ x, w x * |(X x : ℝ)-μ|^h ≤ s^h)
    (hDist : ∀ x, C x → t ≤ |(X x : ℝ)-μ|) :
    (∑ x, if C x then w x else 0) ≤ (s/t)^h := by
  have hTh : 0 < t^h := Real.rpow_pos_of_pos ht _
  rw [Real.div_rpow hs ht.le]
  apply (le_div_iff₀ hTh).mpr
  rw [sum_mul]
  refine (sum_le_sum (fun x _ => ?_)).trans hMoment
  by_cases hx : C x
  · rw [if_pos hx]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le (hDist x hx) hh.le) (hw x)
  · rw [if_neg hx,zero_mul]
    exact mul_nonneg (hw x) (Real.rpow_nonneg (abs_nonneg _) _)

noncomputable def cutoffSurvivalVariance {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (X : Ω → ℤ) (j : ℤ) : ℝ :=
  let p := ∑ x, if j ≤ X x then w x else 0
  p*(1-p)

open Classical in
private theorem survival_both_markov {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (X : Ω → ℤ) (μ h s t : ℝ) (hh : 0 < h) (hs : 0 ≤ s) (ht : 0 < t)
    (hw : ∀ x, 0 ≤ w x) (hw₁ : ∑ x, w x = 1)
    (hMoment : ∑ x, w x*|(X x : ℝ)-μ|^h ≤ s^h) (j : ℤ)
    (hD : (∀ x, j ≤ X x → t ≤ |(X x : ℝ)-μ|) ∨ (∀ x, X x < j → t ≤ |(X x : ℝ)-μ|)) :
    Real.sqrt (cutoffSurvivalVariance w X j) ≤ min 1 ((s/t)^(h/2)) := by
  classical
  let p := ∑ x, if j ≤ X x then w x else 0
  have hp₀ : 0 ≤ p := sum_nonneg fun x _ => by split_ifs <;> simp [hw]
  have hp₁ : p ≤ 1 := hw₁ ▸ (sum_le_sum fun x (_ : x ∈ univ) => by split_ifs <;> simp [hw])
  have hComp : (∑ x, if X x < j then w x else 0) = 1-p := by
    rw [← hw₁,← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hx : j ≤ X x
    · simp [hx,not_lt.mpr hx]
    · simp [hx,lt_of_not_ge hx]
  have hV₀ : 0 ≤ p*(1-p) := mul_nonneg hp₀ (sub_nonneg.mpr hp₁)
  have hV₁ : p*(1-p) ≤ 1 := by
    have H := mul_le_mul hp₁ (show 1-p ≤ 1 by linarith only [hp₀]) (sub_nonneg.mpr hp₁) (by norm_num)
    simpa using H
  have hVar : p*(1-p) ≤ (s/t)^h := by
    rcases hD with H | H
    · have hh' : p*(1-p) ≤ p := by
        have := mul_le_mul_of_nonneg_left (show 1-p ≤ 1 by linarith only [hp₀]) hp₀
        simpa using this
      exact hh'.trans (survival_indicator_rpow_bound w X (fun x => j ≤ X x) μ h s t hh hs ht hw hMoment H)
    · have hh' : p*(1-p) ≤ 1-p := by
        have := mul_le_mul_of_nonneg_right hp₁ (sub_nonneg.mpr hp₁)
        simpa using this
      refine hh'.trans ?_
      rw [← hComp]
      exact (survival_indicator_rpow_bound w X (fun x => X x < j) μ h s t hh hs ht hw hMoment H)
  change Real.sqrt (p*(1-p)) ≤ _
  refine le_min (by simpa using Real.sqrt_le_sqrt hV₁) ?_
  have HH := Real.sqrt_le_sqrt hVar
  rw [Real.sqrt_eq_rpow ((s/t)^h), ← Real.rpow_mul (show 0 ≤ s/t by positivity),
    show h*(1/2)=h/2 by ring] at HH
  exact HH

theorem integer_cutoff_survival_norm {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (X : Ω → ℤ) (μ h s : ℝ) (N : ℕ) (hh : 2 < h) (hs : 0 ≤ s)
    (hw : ∀ x, 0 ≤ w x) (hw₁ : ∑ x, w x = 1)
    (hMoment : ∑ x, w x*|(X x : ℝ)-μ|^h ≤ s^h) :
    let m := round μ
    (∑ j ∈ range N, Real.sqrt (cutoffSurvivalVariance w X (m+(j : ℤ)+1))) +
      (∑ j ∈ range N, Real.sqrt (cutoffSurvivalVariance w X (m-(j : ℤ)))) ≤
        4*(1+1/(h/2-1))*s := by
  classical
  intro m
  have hμ : |μ-(m : ℝ)| ≤ 1/2 := abs_sub_round μ
  have ⟨hm₁,hm₂⟩ := abs_le.mp hμ
  have H₁ (j : ℕ) :
      Real.sqrt (cutoffSurvivalVariance w X (m+(j : ℤ)+1)) ≤
      min 1 (((2*s)/((j : ℝ)+1))^(h/2)) := by
    have H := survival_both_markov w X μ h s (((j : ℝ)+1)/2) (by linarith only [hh]) hs
      (by positivity) hw hw₁ hMoment (m+(j : ℤ)+1) (Or.inl (fun x hx => by
        have HX : (m : ℝ)+j+1 ≤ (X x : ℝ) := by exact_mod_cast hx
        have H₀ := le_abs_self ((X x : ℝ)-μ)
        linarith only [HX,hm₂,H₀,Nat.cast_nonneg (α := ℝ) j]))
    convert H using 3 <;> field_simp <;> ring
  have H₂ (j : ℕ) :
      Real.sqrt (cutoffSurvivalVariance w X (m-(j : ℤ))) ≤
      min 1 (((2*s)/((j : ℝ)+1))^(h/2)) := by
    have H := survival_both_markov w X μ h s (((j : ℝ)+1)/2) (by linarith only [hh]) hs
      (by positivity) hw hw₁ hMoment (m-(j : ℤ)) (Or.inr (fun x hx => by
        have HX : (X x : ℝ)+1 ≤ (m : ℝ)-j := by exact_mod_cast (show X x+1 ≤ m-(j : ℤ) by omega)
        have H₀ := neg_le_abs ((X x : ℝ)-μ)
        linarith only [HX,hm₁,H₀,Nat.cast_nonneg (α := ℝ) j]))
    convert H using 3 <;> field_simp <;> ring
  have H := discrete_clipped_power_sum N (2*s) (h/2) (by positivity) (by linarith only [hh])
  have HA := (sum_le_sum (fun j (_ : j ∈ range N) => H₁ j)).trans H
  have HB := (sum_le_sum (fun j (_ : j ∈ range N) => H₂ j)).trans H
  nlinarith only [HA,HB]

open Classical in
theorem integer_cutoff_survival_interval {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (X : Ω → ℤ) (μ h s : ℝ) (lo hi : ℤ) (hh : 2 < h) (hs : 0 ≤ s)
    (hw : ∀ x, 0 ≤ w x) (hw₁ : ∑ x, w x = 1)
    (hMoment : ∑ x, w x*|(X x : ℝ)-μ|^h ≤ s^h) :
    ∑ j ∈ Icc lo hi, Real.sqrt (cutoffSurvivalVariance w X j) ≤ 4*(1+1/(h/2-1))*s := by
  classical
  let m := round μ
  let N := max (hi-m).toNat (m-lo+1).toNat
  let A := (range N).image (fun j : ℕ => m+(j : ℤ)+1)
  let B := (range N).image (fun j : ℕ => m-(j : ℤ))
  let F (j : ℤ) := Real.sqrt (cutoffSurvivalVariance w X j)
  have hAB : Disjoint A B := by
    apply disjoint_left.mpr
    intro j hj hj'
    obtain ⟨i,_,he⟩ := mem_image.mp hj
    obtain ⟨k,_,hf⟩ := mem_image.mp hj'
    omega
  have hSub : Icc lo hi ⊆ A ∪ B := by
    intro j hj
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hj
    by_cases h : m < j
    · refine mem_union_left _ (mem_image.mpr ⟨(j-m-1).toNat,mem_range.mpr ?_,?_⟩)
      · exact lt_of_lt_of_le (by omega) (le_max_left (hi-m).toNat (m-lo+1).toNat)
      · rw [Int.toNat_of_nonneg (by omega : 0 ≤ j-m-1)]
        omega
    · refine mem_union_right _ (mem_image.mpr ⟨(m-j).toNat,mem_range.mpr ?_,?_⟩)
      · exact lt_of_lt_of_le (by omega) (le_max_right (hi-m).toNat (m-lo+1).toNat)
      · rw [Int.toNat_of_nonneg (by omega : 0 ≤ m-j)]
        omega
  have H := integer_cutoff_survival_norm w X μ h s N hh hs hw hw₁ hMoment
  change ∑ j ∈ Icc lo hi, F j ≤ _
  refine (sum_le_sum_of_subset_of_nonneg hSub (fun j _ _ => Real.sqrt_nonneg _)).trans ?_
  rw [sum_union hAB]
  have hAi : (∑ j ∈ A, F j) = ∑ j ∈ range N, F (m+(j : ℤ)+1) := by
    unfold A
    rw [sum_image (fun i _ j _ he => by omega)]
  have hBi : (∑ j ∈ B, F j) = ∑ j ∈ range N, F (m-(j : ℤ)) := by
    unfold B
    rw [sum_image (fun i _ j _ he => by omega)]
  rw [hAi,hBi]
  exact H

end WindowRanks
