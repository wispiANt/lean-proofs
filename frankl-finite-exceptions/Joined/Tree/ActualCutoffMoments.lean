module

public import Joined.Tree.ActualCutoffMean
public import Joined.Tree.RankCutoffMoments

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- Move a bound on missing mass at depth j to the one-sided tail of
the integer cutoff, whose threshold is 1-j. -/
theorem rejection_shifted_index_bound (d : ℕ → ℝ) (n u p : ℕ) (hu : 0 < u)
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (h₀ : d 0 ≤ 1)
    (hd : ∀ i, 1 ≤ i → i ≤ n → d i ≤ C*((u : ℝ)/i)^p+D/i) :
    ∀ j, 1 ≤ j → j ≤ n → d (j-1) ≤ (1+C*2^p)*((u : ℝ)/j)^p+2*D/j := by
  intro j hj hjn
  by_cases h : j = 1
  · subst j
    have hup : (1 : ℝ) ≤ u := by exact_mod_cast hu
    have hP := one_le_pow₀ hup (n := p)
    simp only [Nat.sub_self,Nat.cast_one,div_one]
    refine h₀.trans (hP.trans ?_)
    have hC' : (1 : ℝ) ≤ 1+C*2^p := le_add_of_nonneg_right (by positivity)
    exact ((one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right hC' (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))
  have hj' : (0 : ℝ) < j := by positivity
  have hsub : (0 : ℝ) < (j-1 : ℕ) := by exact_mod_cast (show 0 < j-1 by omega)
  have hhalf : (j : ℝ) ≤ 2*((j-1 : ℕ) : ℝ) := by exact_mod_cast (show j ≤ 2*(j-1) by omega)
  have ha : (u : ℝ)/(j-1 : ℕ) ≤ 2*((u : ℝ)/j) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hsub hj').mpr
    nlinarith only [mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg u)]
  have hb : D/(j-1 : ℕ) ≤ 2*D/j := by
    apply (div_le_div_iff₀ hsub hj').mpr
    nlinarith only [mul_le_mul_of_nonneg_left hhalf hD]
  have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ (u : ℝ)/(j-1 : ℕ)) ha p) hC
  rw [mul_pow] at hc
  exact (hd (j-1) (by omega) (by omega)).trans (by
    nlinarith only [hb,hc,pow_nonneg (by positivity : 0 ≤ (u : ℝ)/j) p])

/-- The checked positive- and negative-rank bounds give moments of
the actual nested single-row order, with the exact finite clip remainder. -/
theorem actual_single_cutoff_absolute_moment {a : Parameters} (v : Split a) (hm : v.m ≤ a.n)
    (hK : v.K ≤ a.d) (D : Family a.n) (hshift : Shifted D) (M L u h p : ℕ)
    (hu : 0 < u) (hh : 2 ≤ h) (hp : h+1 ≤ p) (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hsize : ∀ z ∈ Ioc (-(M : ℤ)) (L : ℤ), 0 ≤ (v.K : ℤ)+z ∧ (v.K : ℤ)+z ≤ v.m ∧
      0 ≤ (v.g : ℤ)-z ∧ (v.g : ℤ)-z ≤ v.N)
    (hpos : ∀ j : ℕ, 1 ≤ j → j ≤ L → v.p D j ≤ C*((u : ℝ)/j)^p)
    (hneg : ∀ j : ℕ, 1 ≤ j → j ≤ M → v.reject D j ≤ C*((u : ℝ)/j)^p+B/j) :
    let T (π : OrderPair v.m v.N) := lastPassing (-(M : ℤ)) L (fun z =>
      chainPool (π.1.toEmbedding.trans (rankPairInside v hm))
        (π.2.toEmbedding.trans (rankPairOutside v hm)) v.K v.g z ∈ D)
    (𝔼 π, |(T π : ℝ)|^h) ≤
      (h : ℝ)*(2*(2+C*2^p)*(u : ℝ)^h + 2*B*(M : ℝ)^(h-1)) := by
  intro T
  let S := (univ : Finset (OrderPair v.m v.N))
  let w : OrderPair v.m v.N → ℝ := fun _ => (S.card : ℝ)⁻¹
  let F (π : OrderPair v.m v.N) (z : ℤ) :=
    chainPool (π.1.toEmbedding.trans (rankPairInside v hm))
      (π.2.toEmbedding.trans (rankPairOutside v hm)) v.K v.g z ∈ D
  have hw (f : OrderPair v.m v.N → ℝ) : (∑ π ∈ S, w π*f π) = 𝔼 π, f π := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [w,S,card_univ,div_eq_mul_inv,← mul_sum]
    ring
  have hn : (∑ π ∈ S, w π) = 1 := by
    simpa only [mul_one,Fintype.expect_const] using hw (fun _ => 1)
  have hA (z : ℤ) (hz : z ∈ Ioc (-(M : ℤ)) (L : ℤ)) :
      (∑ π ∈ S.filter (fun π => F π z), w π) = v.p D z := by
    have he (π : OrderPair v.m v.N) :
        (if F π z then w π else 0) = w π*(if F π z then 1 else 0) := by split_ifs <;> simp
    rw [sum_filter]
    simp only [he,hw]
    obtain ⟨hi,hii,ho,hoo⟩ := hsize z hz
    exact uniform_order_rank_acceptance v hm hK D z hi hii ho hoo
  have hD (i : ℕ) (hi : -(i : ℤ) ∈ Ioc (-(M : ℤ)) (L : ℤ)) :
      (∑ π ∈ S.filter (fun π => ¬F π (-(i : ℤ))), w π) = v.reject D i := by
    have he (π : OrderPair v.m v.N) :
        (if ¬F π (-(i : ℤ)) then w π else 0) =
          w π*(if chainPool (π.1.toEmbedding.trans (rankPairInside v hm))
            (π.2.toEmbedding.trans (rankPairOutside v hm)) v.K v.g (-(i : ℤ)) ∈ Dᶜ then 1 else 0) := by
      simp only [mem_compl,F]
      split_ifs <;> simp
    rw [sum_filter]
    simp only [he,hw]
    obtain ⟨hi₁,hi₂,hi₃,hi₄⟩ := hsize _ hi
    rw [uniform_order_rank_acceptance v hm hK Dᶜ _ hi₁ hi₂ hi₃ hi₄,Split.p,Split.reject,
      sdiff_eq_inter_compl]
  have hunit : v.reject D 0 ≤ 1 := by
    unfold Split.reject
    exact div_le_one_of_le₀ (by exact_mod_cast card_le_card sdiff_subset) (by positivity)
  have hneg' := rejection_shifted_index_bound (v.reject D) M u p hu C B hC hB hunit hneg
  have hC' : 0 ≤ 1+C*2^p := by positivity
  rw [← hw]
  have hm' := clipped_chain_absolute_moment S w F M L u h p hu hh hp
    (1+C*2^p) (2*B) hC' (by positivity)
    (fun π _ => by dsimp [w]; positivity) hn
    (fun π _ => actual_row_cutoff_nesting v hm D hshift M L hsize π)
    (fun j hj hjL => by
      rw [hA _ (mem_Ioc.mpr ⟨by omega,by omega⟩)]
      exact (hpos j hj hjL).trans (mul_le_mul_of_nonneg_right
        (by have h := one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := p); nlinarith [mul_le_mul_of_nonneg_left h hC])
        (by positivity)))
    (fun j hj hjM => by
      rw [show (1 : ℤ)-j = -((j-1 : ℕ) : ℤ) by omega,hD _ (mem_Ioc.mpr ⟨by omega,by omega⟩)]
      exact hneg' j hj hjM)
  dsimp only at hm'
  exact hm'.trans_eq (by ring)

end WindowTree
