module

public import TT.Bias
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

/-! Adapted from the companion two-point proof, the two-point module Product.
 Arithmetic and structural consequences independent of the rectangle induction. -/
namespace TT
open Finset
variable {n : ℕ} {p : ℝ} {F : Fin 3 → Family n}

theorem empty_row (hp : 0 < p) {i : Fin 3} (h : F i = ∅) :
    (∏ j, mass p (F j)) < p^9 := by
  rw [prod_eq_zero (mem_univ i) (by simp [h,mass])]
  positivity

theorem attain (h : Extremal p F) : Cross F ∧ (∏ i, mass p (F i)) = p^9 := by
  rcases h with ⟨C,hC,h⟩ | ⟨rfl,_,C,hC,h⟩
  · rw [funext h]
    exact ⟨cross_star hC,by simp [mass_star,hC,← pow_mul]⟩
  · rw [funext h]
    exact ⟨cross_five hC,by simp [mass_five_P hC,← pow_mul]⟩

theorem product_power (x : Fin 3 → ℝ) (hx : ∀ i, 0 ≤ x i) (c : ℝ) :
    (∏ i, (x i)^c) = (∏ i, x i)^c := by
  suffices ∀ s : Finset (Fin 3), (∏ i ∈ s, (x i)^c) = (∏ i ∈ s, x i)^c from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, ih, Real.mul_rpow (hx i) (prod_nonneg fun _ _ => hx _)]

theorem mean_product (x : Fin 3 → ℝ) (hx : ∀ i, 0 ≤ x i) {b : ℝ} (hb : 0 < b)
    (hs : ∑ i, x i ^ b ≤ 3) : ∏ i, x i ≤ 1 := by
  have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin 3 => (1:ℝ)/3)
    (fun i => x i ^ b) (by intros; norm_num) (by simp)
    (fun i _ => Real.rpow_nonneg (hx i) _)
  simp only [← Real.rpow_mul (hx _), ← mul_sum] at h
  rw [product_power x hx] at h
  apply (Real.rpow_le_rpow_iff (prod_nonneg fun i _ => hx i) zero_le_one
    (show 0 < b * (1/3) by positivity)).mp
  rw [Real.one_rpow]
  linarith

theorem critical_product_of_sum
    (hs : (∑ i, (mass P (F i) / P^3)^((1:ℝ)/5)) ≤ 3) :
    (∏ i, mass P (F i)) ≤ P^9 := by
  have h := mean_product (fun i => mass P (F i) / P^3)
    (fun i => div_nonneg (mass_nonneg P_pos.le P_lt_one.le _) (pow_nonneg P_pos.le _)) (by norm_num) hs
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul,
    div_le_one (pow_pos P_pos _)] at h
  exact h

def upper (E : Family n) := dual (closure (dual E))

theorem sub_upper (E : Family n) : E ⊆ upper E := by
  intro X hx
  exact mem_dual.mpr (sub_closure _ (mem_dual.mpr (by simpa using hx)))

theorem upper_increasing (E : Family n) : Increasing (upper E) := by
  intro X hx Y h
  apply mem_dual.mpr
  exact down_closure _ _ (mem_dual.mp hx) _ (compl_le_compl h)

theorem upper_cross (hn : 3 ≤ n) (h : Cross F) : Cross (fun i => upper (F i)) := by
  rw [cross_iff hn]
  simp only [upper, dual_dual]
  exact ((cross_iff hn F).mp h).closure_all

theorem bias_exponent (hp : 0 < p) (hu : p ≤ P) :
    ∃ c : ℝ, 1 ≤ c ∧ P^c = p := by
  have hn := Real.log_neg P_pos P_lt_one
  refine ⟨Real.log p / Real.log P, (le_div_iff_of_neg hn).mpr ?_, ?_⟩
  · simpa using Real.log_le_log hp hu
  rw [Real.rpow_def_of_pos P_pos, mul_div_cancel₀ _ hn.ne, Real.exp_log hp]

theorem compare_upper (hp : 0 < p) (hu : p ≤ P) (F : Fin 3 → Family n)
    {c : ℝ} (hc : 1 ≤ c) (he : P^c = p) :
    (∏ i, mass p (F i)) ≤ (∏ i, mass P (upper (F i)))^c := by
  rw [← product_power _ (fun _ => mass_nonneg P_pos.le P_lt_one.le _)]
  apply prod_le_prod₀ (fun i _ => mass_nonneg hp.le (hu.trans P_lt_one.le) _)
  intro i _
  apply (mass_mono hp (lt_of_le_of_lt hu P_lt_one) (sub_upper (F i))).trans
  rw [← he]
  exact lower_bias P_pos P_lt_one hc _ (upper_increasing _)

theorem sharp_upper (hp : 0 < p) (hu : p ≤ P)
    (he : (∏ i, mass p (F i)) = p^9) (hm : Extremal P (fun i => upper (F i))) :
    Extremal p F := by
  have h1 := hu.trans_lt P_lt_one
  have aux (G : Family n) (h : ∀ i, upper (F i) = G)
      (hb : mass p G ≤ p^3) : (∀ i, F i = G) ∧ mass p G = p^3 := by
    have hs (i) : F i ⊆ G := h i ▸ sub_upper (F i)
    have hn (i) : (F i).Nonempty := by
      by_contra! h0
      exact (empty_row hp h0).ne he
    have hpos (i) (_ : i ∈ univ) : 0 < mass p (F i) :=
      sum_pos (fun _ _ => by positivity) (hn i)
    have ha (i) : mass p (F i) = p^3 := by
      refine le_antisymm ((mass_mono hp h1 (hs i)).trans hb) (le_of_not_gt fun ht => ?_)
      have hh := prod_lt_prod₀ hpos (fun j _ => (mass_mono hp h1 (hs j)).trans hb)
        ⟨i,mem_univ _,ht⟩
      rw [he,prod_const,card_univ,Fintype.card_fin,← pow_mul] at hh
      exact (lt_irrefl _) hh
    refine ⟨fun i => Subset.antisymm (hs i) (by
      by_contra hh
      exact ((mass_strict hp h1 ⟨hs i,hh⟩).trans_le hb).ne (ha i)),
      le_antisymm hb ((ha 0).symm.le.trans (mass_mono hp h1 (hs 0)))⟩
  rcases hm with ⟨C,hC,h⟩ | ⟨_,hn,C,hC,h⟩
  · exact .inl ⟨C,hC,(aux _ h (by rw [mass_star,hC])).1⟩
  rcases hu.eq_or_lt with rfl|hlt
  · exact .inr ⟨rfl,hn,C,hC,(aux _ h (mass_five_P hC).le).1⟩
  have ht := five_lt hC hp hlt
  exact False.elim (ht.ne (aux _ h ht.le).2)

end TT
