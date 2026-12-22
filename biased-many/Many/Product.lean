module

public import Many.Charge
public import Many.Reduction
public import Many.Rank

@[expose] public section


open Finset
namespace EF
open Weighted
theorem product_bound (r n t : ℕ) (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (p : ℝ) (hp : 1/2 < p) (hp' : p < 1) (hc : 5/2 ≤ r*(1-p)) :
    ProductResult p r n t := by
  apply product_of_saturated hr ht hn hp hp' hc
  have h0 : 0 < p := by linarith
  have hw : 0 < odds p := div_pos (by linarith) h0
  have hw' : odds p ≤ 1 := (div_le_iff₀ h0).mpr (by linarith)
  have hc' : 5 ≤ (2*r-1)*odds p := by
    unfold odds
    rw [← mul_div_assoc,le_div_iff₀ h0]
    linarith
  have hr6 : 6 ≤ r := by
    by_contra! h
    have h5 : (r:ℝ) ≤ 5 := by exact_mod_cast (show r ≤ 5 by omega)
    linarith [mul_le_mul_of_nonneg_right h5 (sub_pos.mpr hp').le]
  intro m hm h G K hu ne hd hs hb hf hk eq ref prod
  have bd (i) : 2*r*K i < m+1 := by
    obtain ⟨X,_,e,h⟩ := (hk i).attained
    rw [← e]
    exact ThreeWise.sparse_rank (by omega) h
  obtain ⟨i,_,hi⟩ := exists_max_image univ K ⟨⟨0,by omega⟩,mem_univ _⟩
  by_cases low : K i < 2
  · intro j X hx
    rw [mem_ball,inter_univ]
    have := hi j (mem_univ _)
    by_contra! he
    have z := (ref j (X.card-K j) (by omega)).2 (by omega)
    have pos : 0 < ThreeWise.count (G j) (K j+(X.card-K j)) :=
      card_pos.mpr ⟨X,mem_inter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by omega⟩,hx⟩⟩
    omega
  have big := rank_large hr6 hw hw' hc' ref bd prod i (by omega) (hs i) (ne i) (hf i)
  have large (j) : 16/5*(r:ℝ)*K j < ↑(m+1) := by
    rw [Nat.cast_succ]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast hi j (mem_univ _))
      (by positivity)) big
  rw [← eq] at hu
  exact ThreeWise.Weighted.cover hw (fun j => by
    have := ThreeWise.General.eleven hr6 (large j); omega) prod
    (ThreeWise.Weighted.large_prices hr6 hw hw' hc' hu hs large ref)

theorem complete_diagonal (r n t : ℕ) (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (p : ℝ) (hp : 1/2 < p) (hp' : p < 1) (hc : 5/2 ≤ r*(1-p)) :
    Complete p r n t → DiagonalResult p r n t := by
  exact diagonal_of_product (by omega) hn (by linarith) hp'
    (product_bound r n t hr ht hn p hp hp' hc)

theorem divisible_diagonal (r n t : ℕ) (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (p : ℝ) (hp : 1/2 < p) (hp' : p < 1) (hc : 5/2 ≤ r*(1-p)) :
    r ∣ n-t → DiagonalResult p r n t := by
  intro h
  exact complete_diagonal r n t hr ht hn p hp hp' hc
    (complete_of_divisible (by omega) hn (model_rules r n t hr ht hn p hp hp' hc) h)

end EF
