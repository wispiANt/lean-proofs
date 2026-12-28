module

public import Joined.MatchingJointLabelPhase
public import Joined.UniformPrefix

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem complex_sum_div_nat_re {ι : Type*} (s : Finset ι) (f : ι → ℂ) (k : ℕ) :
    ((∑ x ∈ s, f x)/(k : ℂ)).re = (∑ x ∈ s, (f x).re)/(k : ℝ) := by
  rw [← Complex.ofReal_natCast,div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_re]
  have hSum : (∑ x ∈ s, f x).re = ∑ x ∈ s, (f x).re := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => simp only [sum_insert hx,Complex.add_re,ih]
  simp only [hSum,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,div_eq_mul_inv]

private theorem complex_sum_div_nat_im {ι : Type*} (s : Finset ι) (f : ι → ℂ) (k : ℕ) :
    ((∑ x ∈ s, f x)/(k : ℂ)).im = (∑ x ∈ s, (f x).im)/(k : ℝ) := by
  rw [← Complex.ofReal_natCast,div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_im]
  have hSum : (∑ x ∈ s, f x).im = ∑ x ∈ s, (f x).im := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => simp only [sum_insert hx,Complex.add_im,ih]
  simp only [hSum,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,div_eq_mul_inv]

/-- Uniform order prefixes can be used in the complex phase
average, including empty and full prefixes. -/
theorem uniform_order_prefix_phase {n k : ℕ} (hk : k ≤ n) (F : SlicePoint n k → ℂ) :
    let X (o : Equiv.Perm (Fin n)) : SlicePoint n k :=
      ⟨orderedPrefix o k,mem_powersetCard.mpr ⟨subset_univ _,prefix_permutation_card o hk⟩⟩
    (∑ o, F (X o))/(Fintype.card (Equiv.Perm (Fin n)) : ℂ) =
      (∑ Y, F Y)/(Fintype.card (SlicePoint n k) : ℂ) := by
  classical
  intro X
  let A := slice n k
  let f (Y : Row n) : ℝ := if h : Y ∈ A then (F ⟨Y,h⟩).re else 0
  let g (Y : Row n) : ℝ := if h : Y ∈ A then (F ⟨Y,h⟩).im else 0
  have hF (o : Equiv.Perm (Fin n)) : f (orderedPrefix o k) = (F (X o)).re := by
    unfold f
    rw [dif_pos (X o).property]
  have hG (o : Equiv.Perm (Fin n)) : g (orderedPrefix o k) = (F (X o)).im := by
    unfold g
    rw [dif_pos (X o).property]
  have hS (H : A → ℝ) : (∑ Y : A, H Y) = ∑ Y ∈ A.attach, H Y := by
    rw [show (univ : Finset A) = A.attach by ext Y; simp]
  have hRe : (∑ Y ∈ A, f Y) = ∑ Y : A, (F Y).re := by
    rw [hS,← sum_attach A f]
    exact sum_congr rfl fun Y _ => by dsimp only [f]; rw [dif_pos Y.property]
  have hIm : (∑ Y ∈ A, g Y) = ∑ Y : A, (F Y).im := by
    rw [hS,← sum_attach A g]
    exact sum_congr rfl fun Y _ => by dsimp only [g]; rw [dif_pos Y.property]
  have hCard : Fintype.card (SlicePoint n k) = A.card := Fintype.card_coe A
  apply Complex.ext
  · rw [complex_sum_div_nat_re,complex_sum_div_nat_re]
    have H := uniform_order_prefix hk f
    rw [expect_eq_sum_div_card,expect_eq_sum_div_card,card_univ,hRe,← hCard] at H
    simpa only [hF] using H
  · rw [complex_sum_div_nat_im,complex_sum_div_nat_im]
    have H := uniform_order_prefix hk g
    rw [expect_eq_sum_div_card,expect_eq_sum_div_card,card_univ,hIm,← hCard] at H
    simpa only [hG] using H

end WindowRanks
