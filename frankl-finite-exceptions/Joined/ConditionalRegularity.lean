module

public import Joined.EventConditioning
public import Joined.TargetComplementEntropy

@[expose] public section

open Finset Window

namespace WindowRanks

/-- If a set of target unions has nonnegligible probability, restricting
to it still pays only the conditioned entropy budget. Applying this to a
set of deficient complements makes the estimate uniform over such events. -/
theorem complement_missing_after_conditioning {m n k l b c : ℕ}
    (hk : k+b ≤ m) (hl : l+c ≤ n) (p : RowPair m n → ℝ)
    (hp : IsFiniteLaw (productSlice m n k l) p) (D E : Finset (RowPair m n))
    (hE : E ⊆ productSlice m n k l) (α : ℝ) (hα : 0 < α)
    (hαE : ∑ x ∈ E, p x = α) :
    let q (x : RowPair m n) := if x ∈ E then p x / α else 0
    (∑ X ∈ productSlice m n k l, q X *
      density ((productSlice m n b c).filter (PartDisjoint X)) (· ∉ D)) ≤
      density (productSlice m n b c) (· ∉ D) +
        2 * Real.sqrt (max ((b : ℝ) / (m-k : ℕ)) ((c : ℝ) / (n-l : ℕ)) *
          ((cost (productSlice m n k l) p + 1) / α - Real.log α)) := by
  classical
  intro q
  obtain ⟨hq,hbudget⟩ := cost_condition_on_event _ E hE p hp α hα hαE
  have H := target_complement_missing_density hk hl q hq D
  have hfac : 0 ≤ max ((b : ℝ) / (m-k : ℕ)) ((c : ℝ) / (n-l : ℕ)) := by positivity
  have HH := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbudget hfac)
  exact H.trans (add_le_add_right (mul_le_mul_of_nonneg_left HH (by norm_num)) _)

/-- A positive-mass bad event would keep its bad conditional average.
This form directly applies to conditioning on a deficient link after
the target union is revealed. -/
theorem conditional_average_excludes_bad_event {Ω : Type*} [DecidableEq Ω] (S E : Finset Ω)
    (hE : E ⊆ S) (p f : Ω → ℝ) (hp : IsFiniteLaw S p)
    (α b d : ℝ) (hα : 0 < α) (hαE : ∑ x ∈ E, p x = α)
    (hBad : ∀ x ∈ E, b ≤ f x)
    (hEst : (∑ x ∈ S, (if x ∈ E then p x/α else 0) * f x) ≤ d)
    (hmargin : d < b) : False := by
  have he : (∑ x ∈ E, (p x/α)*b) = b := by
    rw [← sum_mul, ← sum_div, hαE, div_self hα.ne', one_mul]
  have hlow : b ≤ ∑ x ∈ S, (if x ∈ E then p x/α else 0) * f x := by
    simp only [ite_mul,zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hE, ← he]
    exact sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_left (hBad x hx) (div_nonneg (hp.1 x (hE hx)) hα.le)
  exact (not_lt_of_ge (hlow.trans hEst)) hmargin

/-- A complement fails a prescribed missing-density threshold with
probability less than ρ whenever the conditioned entropy budget at ρ
leaves a strict gap below that threshold. -/
theorem complement_bad_mass_lt {m n k l b c : ℕ}
    (hk : k+b ≤ m) (hl : l+c ≤ n) (p : RowPair m n → ℝ)
    (hp : IsFiniteLaw (productSlice m n k l) p) (D : Finset (RowPair m n))
    (B ρ δ : ℝ) (hB : 0 ≤ B) (hCost : cost (productSlice m n k l) p ≤ B)
    (hρ : 0 < ρ)
    (hmargin : density (productSlice m n b c) (· ∉ D) +
      2 * Real.sqrt (max ((b : ℝ) / (m-k : ℕ)) ((c : ℝ) / (n-l : ℕ)) *
        ((B+1)/ρ-Real.log ρ)) < δ) :
    (∑ X ∈ (productSlice m n k l).filter
      (fun X => δ ≤ density ((productSlice m n b c).filter (PartDisjoint X)) (· ∉ D)), p X) < ρ := by
  classical
  let S := productSlice m n k l
  let f (X : RowPair m n) := density ((productSlice m n b c).filter (PartDisjoint X)) (· ∉ D)
  let E := S.filter (fun X => δ ≤ f X)
  change (∑ X ∈ E, p X) < ρ
  let α := ∑ X ∈ E, p X
  by_contra! h
  have hα : 0 < α := hρ.trans_le h
  have hEst := complement_missing_after_conditioning hk hl p hp D E (filter_subset _ _) α hα rfl
  have hdiv : (cost S p+1)/α ≤ (B+1)/ρ :=
    (div_le_div_of_nonneg_right (by linarith only [hCost]) hα.le).trans
      (div_le_div_of_nonneg_left (by positivity) hρ h)
  have hlog := Real.log_le_log hρ h
  have hM : 0 ≤ max ((b : ℝ)/(m-k : ℕ)) ((c : ℝ)/(n-l : ℕ)) := by positivity
  apply conditional_average_excludes_bad_event S E (filter_subset _ _) p f hp α δ _ hα rfl
    (fun X hX => (mem_filter.mp hX).2) _ hmargin
  exact hEst.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith only [hdiv,hlog]) hM))
    (by norm_num)) _)

end WindowRanks
