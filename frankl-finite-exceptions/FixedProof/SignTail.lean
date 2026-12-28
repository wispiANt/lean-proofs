module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace Last.Signs

/-- The signed side score averaged over the labels that can be prescribed. -/
noncomputable def mean {α : Type*} (G : Finset α) (y : α → ℝ) : ℝ :=
  (∑ x ∈ G, y x) / G.card

/-- The squared mass of the scores below the prescribed negative margin. -/
noncomputable def tailMass {α : Type*} (I : Finset α) (y : α → ℝ) (ε : ℝ) : ℝ :=
  open Classical in ∑ x ∈ I.filter (fun x => y x < -ε), (y x) ^ 2

/-- Finite (18.9) after the curved comparison, the linear shift and
the uniform Gaussian-weight bound have been evaluated. -/
theorem inequality18_9 {r ψ weighted κ shift signed δ C E L U : ℝ}
    (hκ : 0 ≤ κ) (hκ' : κ ≤ 1)
    (compare : r * ψ - κ * weighted + (1 - κ) * shift ≤ C * δ + E)
    (shift_error : |shift + signed| ≤ L) (uniform_weight : weighted ≤ U) :
    r * ψ - (1 - κ) * signed ≤ C * δ + E + (1 - κ) * L + κ * U := by
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp shift_error).1
    (sub_nonneg.mpr hκ')
  have h₂ := mul_le_mul_of_nonneg_left uniform_weight hκ
  linarith only [compare, h₁, h₂]

/-- The average signed score after applying Lemma 44 to the same cutoff
as (18.9). This form supplies the input to the projected-vector tail. -/
theorem mean_lower {α : Type*} (G : Finset α) (y : α → ℝ)
    (hG : G.Nonempty) {κ M leading comparisonError sizeError : ℝ}
    (hκ : κ < 1) (size : -sizeError ≤ leading)
    (comparison : leading - (1 - κ) * mean G y ≤ comparisonError)
    (small : comparisonError + sizeError ≤ (1 - κ) * M) :
    -M * G.card ≤ ∑ x ∈ G, y x := by
  have product : (1 - κ) * (-M) ≤ (1 - κ) * mean G y := by
    linarith only [size, comparison, small]
  have hm := le_of_mul_le_mul_left product (sub_pos.mpr hκ)
  exact (le_div_iff₀ (by exact_mod_cast card_pos.mpr hG)).mp hm

/-- A finite threshold giving the tail estimate in the vanishing-tilt case.
Here `sizeError` includes the finite negative term from Lemma 44. -/
theorem side_tail_of_comparison {α : Type*} (I : Finset α) (y : α → ℝ)
    {ε κ scale fraction M leading error sizeError : ℝ}
    (hκ : κ < 1) (hscale : 0 < scale) (hfraction : 0 < fraction)
    (hM : 0 ≤ M) (bound : ∀ x ∈ I, |y x| ≤ M)
    (size : -sizeError ≤ leading)
    (small : error + sizeError < (1 - κ) * ε)
    (comparison : ∀ G ⊆ I, G.Nonempty → fraction * scale ^ 2 ≤ (G.card : ℝ) →
      (∀ x ∈ G, y x < -ε) → leading - (1 - κ) * mean G y ≤ error) :
    tailMass I y ε ≤ M ^ 2 * (fraction * scale ^ 2) := by
  classical
  let G := I.filter fun x => y x < -ε
  have hGI : G ⊆ I := filter_subset _ _
  have hneg : ∀ x ∈ G, y x < -ε := fun x hx => (mem_filter.mp hx).2
  have few : (G.card : ℝ) < fraction * scale ^ 2 := by
    by_contra! many
    have pos : (0 : ℝ) < G.card := (by positivity : 0 < fraction * scale ^ 2).trans_le many
    have hG : G.Nonempty := card_pos.mp (by exact_mod_cast pos)
    have hmean : mean G y ≤ -ε := by
      unfold mean
      rw [div_le_iff₀ pos, ← nsmul_eq_mul', ← sum_const]
      exact sum_le_sum fun x hx => (hneg x hx).le
    have key := comparison G hGI hG many hneg
    have mul := mul_le_mul_of_nonneg_left hmean (sub_pos.mpr hκ).le
    linarith only [size, small, key, mul]
  change (∑ x ∈ G, (y x) ^ 2) ≤ _
  calc
    _ ≤ ∑ _x ∈ G, M ^ 2 := sum_le_sum fun x hx => by
      have hx' := bound x (hGI hx)
      nlinarith [abs_nonneg (y x), sq_abs (y x)]
    _ = M ^ 2 * G.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left few.le (sq_nonneg M)

end Last.Signs
