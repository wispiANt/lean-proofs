module

public import Joined.FiniteDoob
public import Joined.FiniteStoppedProcess

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- A weighted conditional average on the finite fiber of a history. -/
noncomputable def finiteHistoryAverage {Ω H : Type*} [Fintype Ω]
    (w f : Ω → ℝ) (h : Ω → H) (x : Ω) : ℝ :=
  let S := univ.filter (fun y => h y = h x)
  (∑ y ∈ S, w y*f y)/(∑ y ∈ S, w y)

theorem finite_history_average_eq_of_hist_eq {Ω H : Type*} [Fintype Ω]
    (w f : Ω → ℝ) (h : Ω → H) {x y : Ω} (hxy : h x = h y) :
    finiteHistoryAverage w f h x = finiteHistoryAverage w f h y := by
  unfold finiteHistoryAverage
  rw [hxy]

open Classical in
/-- Conditional averaging preserves the weighted integral on any union of
history fibers. -/
theorem finite_history_average_integral {Ω H : Type*} [Fintype Ω] [Fintype H]
    (w f : Ω → ℝ) (h : Ω → H) (hw : ∀ x, 0 ≤ w x) (E : H → Prop) :
    (∑ x, if E (h x) then w x*finiteHistoryAverage w f h x else 0) =
    ∑ x, if E (h x) then w x*f x else 0 := by
  classical
  let d (x : Ω) := finiteHistoryAverage w f h x - f x
  have hZero (y : H) : (∑ x ∈ univ.filter (fun x => h x = y), w x*d x) = 0 := by
    let T := univ.filter (fun x => h x = y)
    let u := ∑ x ∈ T, w x
    let v := ∑ x ∈ T, w x*f x
    have hAvg (x : Ω) (hx : x ∈ T) : finiteHistoryAverage w f h x = v/u := by
      have he := (mem_filter.mp hx).2
      simp only [finiteHistoryAverage,he,T,v,u]
    change (∑ x ∈ T, w x*d x) = 0
    simp only [d,mul_sub,sum_sub_distrib]
    rw [sum_congr rfl (fun x hx => by rw [hAvg x hx]),← sum_mul]
    change u*(v/u)-v = 0
    by_cases hu : u = 0
    · have hv : v = 0 := by
        apply sum_eq_zero
        intro x hx
        have hWx := single_le_sum (f := w) (fun z _ => hw z) hx
        rw [show (∑ z ∈ T, w z) = 0 from hu] at hWx
        rw [le_antisymm hWx (hw x),zero_mul]
      simp [hu,hv]
    · field_simp
      ring
  have H := finite_increment_predictable_orthogonal w d h
    (fun y => if E y then (1 : ℝ) else 0) hZero
  have hExpand (x : Ω) :
      w x*(if E (h x) then (1 : ℝ) else 0)*d x =
        (if E (h x) then w x*finiteHistoryAverage w f h x else 0) -
          (if E (h x) then w x*f x else 0) := by
    by_cases h : E (h x) <;> simp [h,d,mul_sub]
  simp only [hExpand,sum_sub_distrib] at H
  exact sub_eq_zero.mp H

open Classical in
/-- For nested finite histories, the first crossing of the conditional
averages gives the weighted Doob crossing inequality. -/
theorem finite_history_first_crossing {Ω H : Type*} [Fintype Ω] [Fintype H]
    (N : ℕ) (w f : Ω → ℝ) (h : ℕ → Ω → H) (hw : ∀ x, 0 ≤ w x)
    (hNested : ∀ i j, i ≤ j → ∀ x y, h j x = h j y → h i x = h i y) (t : ℝ) :
    t*(∑ x, if ∃ i < N, t ≤ finiteHistoryAverage w f (h i) x then w x else 0) ≤
      ∑ x, if ∃ i < N, t ≤ finiteHistoryAverage w f (h i) x then w x*f x else 0 := by
  classical
  let A (i : ℕ) := finiteHistoryAverage w f (h i)
  let E (i : ℕ) (x : Ω) := t ≤ A i x ∧ ∀ j < i, A j x < t
  have hHit (x : Ω) : (∃ i < N, t ≤ A i x) ↔ ∃ i < N, E i x := by
    constructor
    · intro hx
      let P (i : ℕ) := i < N ∧ t ≤ A i x
      have hP : ∃ i, P i := hx
      refine ⟨Nat.find hP,(Nat.find_spec hP).1,(Nat.find_spec hP).2,?_⟩
      intro j hj
      exact lt_of_not_ge fun h => Nat.find_min hP hj ⟨hj.trans (Nat.find_spec hP).1,h⟩
    · exact fun ⟨i,hi,h⟩ => ⟨i,hi,h.1⟩
  have hExcl (x : Ω) (i j : ℕ) (hi : E i x) (hj : E j x) : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact (not_lt_of_ge hi.1 (hj.2 i h)).elim
    · exact h
    · exact (not_lt_of_ge hj.1 (hi.2 j h)).elim
  have hSplit (W : Ω → ℝ) (x : Ω) :
      (if ∃ i < N, t ≤ A i x then W x else 0) = ∑ i ∈ range N, if E i x then W x else 0 := by
    by_cases hx : ∃ i < N, E i x
    · rw [if_pos ((hHit x).mpr hx)]
      obtain ⟨i,hi,hi'⟩ := hx
      rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
      · simp [hi']
      · intro j _ hj
        simp [show ¬E j x from fun h => hj (hExcl x j i h hi')]
    · rw [if_neg (fun h => hx ((hHit x).mp h))]
      exact (sum_eq_zero (fun i hi => if_neg (fun h => hx ⟨i,mem_range.mp hi,h⟩))).symm
  have hMeas (i : ℕ) (x y : Ω) (he : h i x = h i y) : E i x ↔ E i y := by
    have hA (j : ℕ) (hj : j ≤ i) : A j x = A j y :=
      finite_history_average_eq_of_hist_eq w f (h j) (hNested j i hj x y he)
    simp only [E,hA i le_rfl]
    constructor <;> intro H <;> refine ⟨H.1,?_⟩ <;> intro j hj
    · rw [← hA j hj.le]; exact H.2 j hj
    · rw [hA j hj.le]; exact H.2 j hj
  have hInt (i : ℕ) :
      (∑ x, if E i x then w x*A i x else 0) = ∑ x, if E i x then w x*f x else 0 := by
    let F (y : H) := ∃ z, h i z = y ∧ E i z
    have hf (x : Ω) : F (h i x) ↔ E i x :=
      ⟨fun ⟨z,hz,h⟩ => (hMeas i z x hz).mp h,fun h => ⟨x,rfl,h⟩⟩
    simpa only [hf] using finite_history_average_integral w f (h i) hw F
  change t*(∑ x, if ∃ i < N, t ≤ A i x then w x else 0) ≤
    ∑ x, if ∃ i < N, t ≤ A i x then w x*f x else 0
  rw [sum_congr rfl (fun x _ => hSplit w x),sum_congr rfl (fun x _ => hSplit (fun x => w x*f x) x)]
  rw [sum_comm (s := univ),sum_comm (s := univ),mul_sum]
  apply sum_le_sum
  intro i _
  rw [← hInt i,mul_sum]
  apply sum_le_sum
  intro x _
  split_ifs with hx
  · rw [mul_comm t (w x)]
    exact mul_le_mul_of_nonneg_left hx.1 (hw x)
  · rw [mul_zero]

open Classical in
/-- Doob's squared maximal inequality for a conditional average over
nested finite histories. The maximum is taken over precisely the
specified observation times. -/
theorem finite_history_doob_l2 {Ω H : Type*} [Fintype Ω] [Fintype H]
    (N : ℕ) (w f X : Ω → ℝ) (h : ℕ → Ω → H) (B : ℝ)
    (hB : 0 ≤ B) (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x)
    (hX : ∀ x, X x ∈ Set.Icc 0 B)
    (hNested : ∀ i j, i ≤ j → ∀ x y, h j x = h j y → h i x = h i y)
    (hMax : ∀ t ∈ Set.Icc 0 B, ∀ x,
      (t ≤ X x) ↔ ∃ i < N, t ≤ finiteHistoryAverage w f (h i) x) :
    (∑ x, w x*(X x)^2) ≤ 4*(∑ x, w x*(f x)^2) := by
  apply finite_doob_l2_of_crossing w X f B hB hw hX hf
  intro t ht
  simp only [hMax t ht]
  exact finite_history_first_crossing N w f h hw hNested t

end WindowRanks
