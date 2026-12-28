module

public import Joined.AvoidingMixedResizeNorm
public import Joined.PairCentralFieldMeans

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem avoiding_part_rows_complement {n k : ℕ} (X : Row n) :
    hiddenPartRows .avoids k X = Xᶜ.powersetCard k := by
  ext Y
  simp [hiddenPartRows,slice,mem_powersetCard,subset_compl_iff_disjoint_left,
    disjoint_comm (a := X),and_comm]

private theorem resize_rows_shrink {n k d : ℕ} (X : Row n) (hX : X.card = k) (hd : d ≤ k) :
    prefixResizeRows k d X = X.powersetCard d := by
  by_cases h : k ≤ d
  · have he : d = k := le_antisymm hd h
    subst d
    rw [prefixResizeRows,if_pos le_rfl]
    ext Y
    simp only [slice,mem_filter,mem_powersetCard,subset_univ,true_and]
    constructor
    · rintro ⟨hY,hXY⟩
      have H : X = Y := eq_of_subset_of_card_le hXY (hY.trans hX.symm).le
      subst Y
      exact ⟨Subset.rfl,hX⟩
    · rintro ⟨hYX,hY⟩
      have H : Y = X := eq_of_subset_of_card_le hYX (hX.trans hY.symm).le
      subst Y
      exact ⟨hX,Subset.rfl⟩
  · rw [prefixResizeRows,if_neg h]

/-- The actual partner rank law differs from the fresh avoiding
rank law by O(|j|/min(K,g)) on the first central row. -/
theorem central_partner_rank_comparison :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
      (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
      (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
      (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N)
      (hK₀ : K₀ ≤ min b.K b.g) (j : ℤ) (hj : |j| ≤ (M : ℤ)),
    let D := C*(|j| : ℤ)/min b.K b.g
    (𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g,
      (centralPartnerRankMean f j U V-
        (pairAvoidingField f j).value b (rankPairRow b hm (U,V)))^2) ≤ D^2 := by
  obtain ⟨K₀,C,hC,H⟩ := avoiding_mixed_resize_square_bound
  refine ⟨K₀,C,hC,?_⟩
  intro a b M L f hf hm hKM hgM hKi hgi hK₀ j hj D
  obtain ⟨hj₁,hj₂⟩ := abs_le.mp hj
  let k := ((b.K : ℤ)+j).toNat
  let l := ((b.g : ℤ)-j).toNat
  let G (A : Row b.m) (B : Row b.N) := private_rank_mean f j (rankPairRow b hm (A,B))
  have hk : (k : ℤ) = (b.K : ℤ)+j := Int.toNat_of_nonneg (by omega)
  have hl : (l : ℤ) = (b.g : ℤ)-j := Int.toNat_of_nonneg (by omega)
  have hN : (0 : ℝ) < min b.K b.g := by exact_mod_cast (show 0 < min b.K b.g by omega)
  have hSquare : (𝔼 A ∈ slice b.m k, 𝔼 B ∈ slice b.N l, (G A B)^2) ≤ 1 := by
    let F := pairAvoidingField f j
    have hF (X : Row a.n) : |F.test X| ≤ 1 := by
      change |private_rank_mean f j X| ≤ 1
      exact abs_le.mpr ⟨le_trans (by norm_num) (private_rank_mean_mem_unit f hf j X).1,
        (private_rank_mean_mem_unit f hf j X).2⟩
    have h := product_bounded_field_square_root hm F hF
      (by change k ≤ b.m; omega) (by change l ≤ b.N; omega)
    exact (Real.sqrt_le_iff.mp h).2.trans_eq (by norm_num)
  have hfiber (X : Row b.m) (Y : Row b.N) (hX : X.card = b.K) (hY : Y.card = b.g) :
      (𝔼 o ∈ centralOrderFiber b X Y, private_rank_mean f j ((chainOfOrders o).row j)) =
        𝔼 A ∈ prefixResizeRows b.K k X, 𝔼 B ∈ prefixResizeRows b.g l Y, G A B :=
    central_order_fiber_rank_law hm j (by omega) (by omega) (by omega) (by omega)
      X Y hX hY (private_rank_mean f j)
  have hIdeal (U : Row b.m) (V : Row b.N) :
      (pairAvoidingField f j).value b (rankPairRow b hm (U,V)) =
        𝔼 A ∈ Uᶜ.powersetCard k, 𝔼 B ∈ Vᶜ.powersetCard l, G A B := by
    rw [hidden_field_value_coordinates]
    simp only [pairAvoidingField,avoiding_part_rows_complement]
    rfl
  by_cases h : 0 ≤ j
  · let t := j.toNat
    have ht : (t : ℤ) = j := Int.toNat_of_nonneg h
    have hRank : k = b.K+t := by omega
    have hM := H b.m b.N b.K b.g b.K b.g t l (by omega) (by omega) (by omega) (by omega)
      ((hK₀.trans (min_le_left _ _)).trans (by omega)) (by omega) (by omega) G
    dsimp only at hM
    rw [← hRank] at hM
    have hScalar : ((t : ℝ)*C/((b.K : ℝ)+(b.K+1 : ℕ))) ≤ D := by
      dsimp only [D]
      rw [show (t : ℝ) = (|j| : ℤ) by exact_mod_cast (ht.trans (abs_of_nonneg h).symm),mul_comm C]
      have hMin : ((min b.K b.g : ℕ) : ℝ) ≤ b.K := by
        exact_mod_cast min_le_left b.K b.g
      exact div_le_div_of_nonneg_left (by positivity) hN
        (hMin.trans (le_add_of_nonneg_right (by positivity)))
    refine (le_of_eq ?_).trans (hM.trans ?_)
    · apply expect_congr rfl
      intro U _
      apply expect_congr rfl
      intro V _
      rw [hIdeal]
      congr 2
      unfold centralPartnerRankMean
      change (𝔼 X ∈ Uᶜ.powersetCard b.K, 𝔼 Y ∈ Vᶜ.powersetCard b.g,
        𝔼 o ∈ centralOrderFiber b X Y, private_rank_mean f j ((chainOfOrders o).row j)) = _
      apply expect_congr rfl
      intro X hX
      apply expect_congr rfl
      intro Y hY
      rw [hfiber X Y (mem_powersetCard.mp hX).2 (mem_powersetCard.mp hY).2,
        resize_rows_shrink Y (mem_powersetCard.mp hY).2 (by omega)]
      simp only [prefixResizeRows,if_pos (by omega : b.K ≤ k)]
    · exact (mul_le_of_le_one_right (sq_nonneg _) hSquare).trans
        (pow_le_pow_left₀ (by positivity) hScalar 2)
  · let t := (-j).toNat
    have ht : (t : ℤ) = -j := Int.toNat_of_nonneg (by omega)
    have hRank : l = b.g+t := by omega
    have hM := H b.N b.m b.g b.K b.g b.K t k (by omega) (by omega) (by omega) (by omega)
      ((hK₀.trans (min_le_right _ _)).trans (by omega)) (by omega) (by omega) (fun B A => G A B)
    dsimp only at hM
    rw [← hRank,expect_comm (slice b.N b.g),expect_comm (slice b.N l)] at hM
    have hScalar : ((t : ℝ)*C/((b.g : ℝ)+(b.g+1 : ℕ))) ≤ D := by
      dsimp only [D]
      rw [show (t : ℝ) = (|j| : ℤ) by exact_mod_cast (ht.trans (abs_of_neg (lt_of_not_ge h)).symm),mul_comm C]
      have hMin : ((min b.K b.g : ℕ) : ℝ) ≤ b.g := by
        exact_mod_cast min_le_right b.K b.g
      exact div_le_div_of_nonneg_left (by positivity) hN
        (hMin.trans (le_add_of_nonneg_right (by positivity)))
    refine (le_of_eq ?_).trans (hM.trans ?_)
    · apply expect_congr rfl
      intro U _
      apply expect_congr rfl
      intro V _
      rw [hIdeal,expect_comm (Uᶜ.powersetCard k)]
      congr 2
      unfold centralPartnerRankMean
      change (𝔼 X ∈ Uᶜ.powersetCard b.K, 𝔼 Y ∈ Vᶜ.powersetCard b.g,
        𝔼 o ∈ centralOrderFiber b X Y, private_rank_mean f j ((chainOfOrders o).row j)) = _
      rw [expect_comm (Uᶜ.powersetCard b.K)]
      apply expect_congr rfl
      intro Y hY
      apply expect_congr rfl
      intro X hX
      rw [hfiber X Y (mem_powersetCard.mp hX).2 (mem_powersetCard.mp hY).2,
        resize_rows_shrink X (mem_powersetCard.mp hX).2 (by omega)]
      simp only [prefixResizeRows,if_pos (by omega : b.g ≤ l)]
      rw [expect_comm]
    · exact (mul_le_of_le_one_right (sq_nonneg _) hSquare).trans
        (pow_le_pow_left₀ (by positivity) hScalar 2)

end WindowRanks
