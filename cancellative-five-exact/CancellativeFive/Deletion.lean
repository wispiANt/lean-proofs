module

public import CancellativeFive.Constrained

@[expose] public section

namespace CancellativeFive.Weighted
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {H : Finset (Finset V)} {x : V → ℝ}

/-- The term of order two already suffices to compare the two thresholds. -/
private theorem deletion_ratio {a : ℝ} (ha : 0 < a) (hb : a ≤ 7/450) :
    379/400 * (1-a)^5 < 19/20 * (1-5*a) := by
  have hq : (1-a)^5 ≤ 1-5*a+10*a^2 := by
    have hn : 0 ≤ a^3 * (10-5*a+a^2) :=
      mul_nonneg (pow_nonneg ha.le _) (by nlinarith [sq_nonneg a])
    linarith only [hn]
  have h2 := pow_le_pow_left₀ ha.le hb 2
  linarith only [h2,hb,hq]

private theorem poly_delete_scaled (hc : Canc H) (x : V → ℝ) (i : V) :
    poly (restr H (univ.erase i)) (fun j => x j / (1 - x i)) =
      (poly H x - x i * dpoly H x i) / (1 - x i)^5 := by
  let S := (univ : Finset V).erase i
  have eq : (H.filter (· ⊆ S)) = H.filter (fun E => i ∉ E) := by
    ext E
    rw [mem_filter, mem_filter]
    exact and_congr_right fun _ =>
      ⟨fun hs hi => (mem_erase.mp (hs hi)).1 rfl, fun hn j hj =>
        mem_erase.mpr ⟨fun h => hn (h ▸ hj), mem_univ _⟩⟩
  have split : (∑ E ∈ H.filter (· ⊆ S), ∏ j ∈ E, x j) = poly H x - x i * dpoly H x i := by
    rw [eq, poly, dpoly, mul_sum, ← sum_filter_add_sum_filter_not H (fun E => i ∈ E)
      (fun E => ∏ j ∈ E, x j)]
    have incident : ∀ E ∈ H.filter (i ∈ ·), x i * (∏ j ∈ E.erase i, x j) = ∏ j ∈ E, x j :=
      fun E he => mul_prod_erase E x (mem_filter.mp he).2
    rw [sum_congr rfl incident]
    ring
  rw [← split, poly, restr, sum_image fun A hA B hB h =>
    pre_inj (mem_filter.mp hA).2 (mem_filter.mp hB).2 h, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun E he => ?_
  obtain ⟨heH, heS⟩ := mem_filter.mp he
  rw [prod_div_distrib, prod_const, card_pre heS, hc.1 E heH, prod_pre heS, div_eq_mul_inv]

/-- A coordinate small enough to delete would violate the seventeen-point gap. -/
theorem deletion18 (hc : Canc H)
    (hu : ∀ E ∈ H, ∀ F ∈ H, 4 ≤ (E ∩ F).card → E = F)
    (ht : Fintype.card V = 18) (hx : x ∈ Simplex V)
    (pos : ∀ i, 0 < x i) (hs : ∀ i, dpoly H x i = 5 * poly H x)
    (he : ∀ E ∈ H, (∑ i ∈ E, x i) < 87/100) (hl : 19/20 ≤ 3125 * poly H x)
    (h17 : LocalGap (379/400) 17) (i : V) : 7/450 < x i := by
  by_contra! hi
  have h1 : 0 < 1 - x i := by linarith only [hi]
  let S := (univ : Finset V).erase i
  let y : S → ℝ := fun j => x j / (1 - x i)
  have hy : y ∈ Simplex S := by
    refine ⟨fun j => div_nonneg (hx.1 j) h1.le, ?_⟩
    unfold y
    simp only [div_eq_mul_inv, ← sum_mul, sum_coe_sort S x]
    have ss : (∑ j ∈ S, x j) = 1 - x i :=
      eq_sub_of_add_eq ((sum_erase_add univ x (mem_univ i)).trans hx.2)
    rw [ss, mul_inv_cancel₀ h1.ne']
  have hed : ∀ E ∈ restr H S, (∑ j ∈ E, y j) ≤ 47/50 := by
    intro E hE
    obtain ⟨F, hf, hfs, rfl⟩ := mem_restr.mp hE
    have sm : ∑ j ∈ pre S F, x j = ∑ j ∈ F, x j := by
      conv_rhs => rw [← pre_map hfs]
      rw [sum_map]
      rfl
    unfold y
    simp only [div_eq_mul_inv, ← sum_mul, sm]
    rw [← div_eq_mul_inv, div_le_iff₀ h1]
    linarith only [he F hf, hi]
  have hcard : Fintype.card S ≤ 17 := by
    rw [Fintype.card_coe, show S = univ.erase i from rfl,
      card_erase_of_mem (mem_univ i), card_univ, ht]
  have hu' : U4 (restr H S) := u4_restr fun E he F hf _ _ => hu E he F hf
  have gap := separation17_of_local h17 (canc_restr hc S) hu' hcard hy hed
  unfold y S at gap
  rw [poly_delete_scaled hc x i, hs i, ← mul_div_assoc, div_lt_iff₀ (pow_pos h1 5)] at gap
  have lb := mul_le_mul_of_nonneg_right hl (show 0 ≤ 1 - 5 * x i by linarith only [hi])
  linarith only [lb,gap,deletion_ratio (pos i) hi]

end CancellativeFive.Weighted
