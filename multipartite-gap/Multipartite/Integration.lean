module
public import Multipartite.RoundAll
public import Multipartite.Construction
@[expose] public section
namespace Gap.Construction
open Finset Real Law Inner
open scoped Classical
variable {X B O D : Type} [Fintype X] [Fintype B] [Fintype O] [Fintype D]

theorem rounding {M d T n q L m : ℕ} {t u a : ℝ} (ht : 0 < t)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (ht' : t ≤ T)
    (ha : a + t + L ≤ T) (ha' : 0 ≤ a) (hs : q ≤ T) (hm : 0 < m)
    (meanB : ∀ j : ℕ, a < j → q * (((j : ℝ)+L)/t) ≤ (1-u)*j)
    (budget : (n : ℝ)/t/m +
      (Fintype.card (O ⊕ D) : ℝ) * (2^Fintype.card B * (((T : ℝ)+1) * exp (-(u^2*a)/2))^(d+1)) < 1) :
    Rounding X B O D M d T n q L m := by
  intro W Y b _ ho hy w U h
  have H : (∑ x, (w x : ℝ)) + T * (U.card : ℝ) < n := by exact_mod_cast h
  have H' : (U.card : ℝ) + (∑ x, (w x : ℝ))/t ≤ n / t := by
    rw [← le_sub_iff_add_le, ← sub_div, le_div_iff₀ ht]
    nlinarith [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) U.card)]
  have over (i : O ⊕ D) : Light b (Mix W Y i) q d := by
    cases i with
    | inl o => exact ho o
    | inr y => exact hy y
  obtain ⟨S,hU,hS,hl,good⟩ := simultaneous (Mix W Y) b w U ht hu hu' L T q m d ht'
    ha ha' hs hm meanB over ((add_le_add_left
      (div_le_div_of_nonneg_right H' (Nat.cast_nonneg m)) _).trans_lt budget)
  refine ⟨S,hU,hS,hl,?_,fun y => good (.inr y)⟩
  intro o
  obtain ⟨H,hH,cap,rob⟩ := good (.inl o)
  refine ⟨H,hH,cap,?_⟩
  intro i J hj hn
  obtain ⟨x,hx,hx'⟩ := rob i J hj hn
  exact ⟨x,hx,by omega⟩
end Gap.Construction
