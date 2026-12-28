module

public import FixedProof.Locate.Tilt3

@[expose] public section

/-!
# The linear term of Lemma 54, averaged over the rows

`𝔼 i, E (G · lin (vrow i)) = ⟨cen G, vbar⟩` exactly, with `vbar` explicit; in the notation of the paper
`vbar = n²/(r d (n-d)) (w⁺ - w⁻) + O(u/n)`, w⁻ = (h/n) f, w⁺ = (g/n) w.
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

variable {r n d h g : ℕ}

/-- the averaged weight vector -/
noncomputable def vbar (r n d h g : ℕ) (f w : Fin n → ℝ) (y : Fin n) : ℝ :=
  (2 * g / (r * d) - ((r : ℝ) - 2) * g / (r * ((n - d : ℕ) : ℝ))) * (w y - 1) - h / ((n - d : ℕ) : ℝ) * (f y - 1)

lemma sum_rep_rows [NeZero r] (L : Layout r n d h g) : ∑ i : Fin r, ((L.rep ∩ L.S i).card : ℝ) = 2 * g := by
  have : ∑ i : Fin r, (L.rep ∩ L.S i).card = ∑ x ∈ L.rep, (univ.filter fun i => x ∈ L.S i).card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, filter_mem_eq_inter]
  have e : ∑ x ∈ L.rep, (univ.filter fun i => x ∈ L.S i).card = 2 * g := by
    rw [sum_congr rfl L.rep_two, sum_const, L.rep_card, smul_eq_mul, mul_comm]
  rw [← Nat.cast_sum, this, e]; push_cast; rfl

lemma card_rep_row (L : Layout r n d h g) (i : Fin r) : ((L.rep \ L.S i).card : ℝ) = g - (L.rep ∩ L.S i).card := by
  have := card_sdiff_add_card_inter L.rep (L.S i); rw [L.rep_card] at this
  have : ((L.rep \ L.S i).card : ℝ) + (L.rep ∩ L.S i).card = g := by exact_mod_cast this
  linarith

theorem lin_avg [NeZero r] {f w : Fin n → ℝ} {A z : ℝ} (W : Wt n h g f w A z) (L : Layout r n d h g) (G : Finset (Fin n) → ℝ) :
    𝔼 i : Fin r, E d (fun X => G X * Last.lin (vrow L f w i) X) = ∑ x, vbar r n d h g f w x * cen d G x := by
  have e1 : ∀ i, E d (fun X => G X * Last.lin (vrow L f w i) X) = ∑ x, vrow L f w i x * cen d G x := fun i =>
    (inner_cen (W.vrow_sum L i) G).symm
  simp only [e1]
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fin, sum_comm, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul, div_eq_iff (by exact_mod_cast (NeZero.ne r))]
  have pt : ∀ i, vrow L f w i x = ((L.rep ∩ L.S i).card : ℝ) * ((w x - 1) / d + (w x - 1) / ((n - d : ℕ) : ℝ)) -
      ((h : ℝ) / ((n - d : ℕ) : ℝ) * (f x - 1) + g / ((n - d : ℕ) : ℝ) * (w x - 1)) := fun i => by
    unfold vrow rowV vS vO; rw [card_rep_row]; ring
  simp only [pt]
  rw [sum_sub_distrib, ← sum_mul, sum_rep_rows, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have r0 : (r : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne r)
  unfold vbar
  by_cases hd : (d : ℝ) = 0
  · simp only [hd, mul_zero, div_zero, zero_add, zero_sub]; field_simp; ring
  by_cases hm : ((n - d : ℕ) : ℝ) = 0
  · simp only [hm, mul_zero, div_zero, add_zero, sub_zero, zero_mul]; field_simp
  field_simp; ring

end Locate
