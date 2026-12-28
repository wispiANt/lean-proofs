module

public import Joined.Tree.ActualRankBalance
public import Joined.Tree.CompletedNodeLaw

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- The cutoff mean of the actual single-row order is exactly
the signed difference of the positive and negative rank masses. -/
theorem actual_single_cutoff_mean {a : Parameters} (v : Split a) (hm : v.m ≤ a.n)
    (hK : v.K ≤ a.d) (D : Family a.n) (M L : ℕ)
    (hsize : ∀ z ∈ Ioc (-(M : ℤ)) (L : ℤ), 0 ≤ (v.K : ℤ)+z ∧ (v.K : ℤ)+z ≤ v.m ∧
      0 ≤ (v.g : ℤ)-z ∧ (v.g : ℤ)-z ≤ v.N)
    (hnest : ∀ (π : OrderPair v.m v.N) z t, -(M : ℤ) < z → z ≤ t → t ≤ (L : ℤ) →
      chainPool (π.1.toEmbedding.trans (rankPairInside v hm))
        (π.2.toEmbedding.trans (rankPairOutside v hm)) v.K v.g t ∈ D →
      chainPool (π.1.toEmbedding.trans (rankPairInside v hm))
        (π.2.toEmbedding.trans (rankPairOutside v hm)) v.K v.g z ∈ D) :
    let T (π : OrderPair v.m v.N) := lastPassing (-(M : ℤ)) L (fun z =>
      chainPool (π.1.toEmbedding.trans (rankPairInside v hm))
        (π.2.toEmbedding.trans (rankPairOutside v hm)) v.K v.g z ∈ D)
    (𝔼 π, (T π : ℝ)) =
      (∑ i ∈ range L, v.p D (i+1 : ℕ))-(∑ i ∈ range M, v.reject D i) := by
  intro T
  let P (π : OrderPair v.m v.N) (z : ℤ) :=
    chainPool (π.1.toEmbedding.trans (rankPairInside v hm))
      (π.2.toEmbedding.trans (rankPairOutside v hm)) v.K v.g z ∈ D
  let Z := Ioc (-(M : ℤ)) (L : ℤ)
  have he (π : OrderPair v.m v.N) :
      (T π : ℝ) = -(M : ℝ)+∑ z ∈ Z, if P π z then (1 : ℝ) else 0 := by
    change ((lastPassing (-(M : ℤ)) L (P π) : ℤ) : ℝ) = _
    rw [lastPassing_rank_sum (by omega) (P π) (hnest π)]
    simp only [Int.cast_add,Int.cast_natCast,Int.cast_neg,Int.cast_sum,Int.cast_ite,
      Int.cast_one,Int.cast_zero,Z]
  have hA (z : ℤ) (hz : z ∈ Z) : (𝔼 x, if P x z then (1 : ℝ) else 0) = v.p D z := by
    obtain ⟨hi,hii,ho,hoo⟩ := hsize z hz
    exact uniform_order_rank_acceptance v hm hK D z hi hii ho hoo
  have hmean := expect_congr (s := (univ : Finset (OrderPair v.m v.N))) rfl (fun π _ => he π)
  rw [expect_add_distrib,Fintype.expect_const,expect_sum_comm,sum_congr rfl hA] at hmean
  let neg := (range M).image (fun i : ℕ => -(i : ℤ))
  let pos := (range L).image (fun i : ℕ => ((i+1 : ℕ) : ℤ))
  have hdis : Disjoint neg pos := by
    refine disjoint_left.mpr fun j hj hk => ?_
    obtain ⟨i,_,hi⟩ := mem_image.mp hj
    obtain ⟨k,_,hk⟩ := mem_image.mp hk
    omega
  have hZ : Z = neg ∪ pos := by
    ext z
    simp only [Z,neg,pos,mem_Ioc,mem_union,mem_image,mem_range]
    constructor
    · intro hz
      rcases le_or_gt z 0 with h | h
      · have h' := Int.toNat_of_nonneg (neg_nonneg.mpr h)
        exact Or.inl ⟨(-z).toNat,by omega,by omega⟩
      · have h' := Int.toNat_of_nonneg (show 0 ≤ z-1 by omega)
        exact Or.inr ⟨(z-1).toNat,by omega,by omega⟩
    · rintro (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩) <;> omega
  have hr (i : ℕ) (hi : i ∈ range M) : v.p D (-(i : ℤ)) = 1-v.reject D i := by
    have hzi : -(i : ℤ) ∈ Z := by rw [hZ]; exact mem_union_left _ (mem_image_of_mem _ hi)
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hsize _ hzi
    have hpos := (rank_nonempty_of_bounds hm hK h₁ h₂ h₃ h₄).card_pos
    have hc := card_sdiff_add_card_eq_card (s := v.rank (-(i : ℤ)) ∩ D) (t := v.rank (-(i : ℤ)))
      inter_subset_left
    rw [show v.rank (-(i : ℤ)) \ (v.rank (-(i : ℤ)) ∩ D) = v.rank (-(i : ℤ)) \ D by ext X; simp] at hc
    unfold Split.p Split.reject
    have hn : ((v.rank (-(i : ℤ))).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hpos).ne'
    have hc' : (((v.rank (-(i : ℤ)) \ D).card : ℕ) : ℝ) +
        (v.rank (-(i : ℤ)) ∩ D).card = (v.rank (-(i : ℤ))).card := by exact_mod_cast hc
    field_simp
    linarith only [hc']
  have hn : (∑ j ∈ neg, v.p D j) = (M : ℝ)-(∑ i ∈ range M, v.reject D i) := by
    rw [sum_image (fun i _ j _ h => by omega),sum_congr rfl hr,sum_sub_distrib]
    simp [nsmul_eq_mul]
  have hp : (∑ j ∈ pos, v.p D j) = ∑ i ∈ range L, v.p D (i+1 : ℕ) :=
    sum_image (fun i _ j _ h => by omega)
  rw [hZ,sum_union hdis,hn,hp] at hmean
  linarith only [hmean]

end WindowTree

namespace WindowTree

/-- On the actual increasing split, the rank test of a shifted
family is nested for every realization of the two orders. -/
theorem actual_row_cutoff_nesting {a : Parameters} (v : Split a) (hm : v.m ≤ a.n)
    (D : Family a.n) (hD : Shifted D) (M L : ℕ)
    (hsize : ∀ z ∈ Ioc (-(M : ℤ)) (L : ℤ), 0 ≤ (v.K : ℤ)+z ∧ (v.K : ℤ)+z ≤ v.m ∧
      0 ≤ (v.g : ℤ)-z ∧ (v.g : ℤ)-z ≤ v.N)
    (π : OrderPair v.m v.N) :
    let P (z : ℤ) := chainPool (π.1.toEmbedding.trans (rankPairInside v hm))
      (π.2.toEmbedding.trans (rankPairOutside v hm)) v.K v.g z ∈ D
    ∀ z t, -(M : ℤ) < z → z ≤ t → t ≤ (L : ℤ) → P t → P z := by
  intro P z t hz hzt ht hp
  let σ := π.1.toEmbedding.trans (rankPairInside v hm)
  let τ := π.2.toEmbedding.trans (rankPairOutside v hm)
  have hσ : univ.map σ = initialSegment a.n v.m :=
    (permuted_order_labels _ _).trans (map_orderEmbOfFin_univ _ _)
  have hτ : univ.map τ = (initialSegment a.n v.m)ᶜ :=
    (permuted_order_labels _ _).trans (map_orderEmbOfFin_univ _ _)
  have hd : Disjoint (univ.map σ) (univ.map τ) := by rw [hσ,hτ]; exact disjoint_compl_right
  have hnext (w : ℤ) (hl : -(M : ℤ) < w) (hu : w ≤ L)
      (h : w = -(M : ℤ) ∨ P w) : w-1 = -(M : ℤ) ∨ P (w-1) := by
    by_cases hbot : w-1 = -(M : ℤ)
    · exact Or.inl hbot
    · have hcur := hsize w (mem_Ioc.mpr ⟨hl,hu⟩)
      have hprev := hsize (w-1) (mem_Ioc.mpr ⟨by omega,by omega⟩)
      obtain ⟨x,hx,y,hy,hx',hy',he⟩ := chainBlock_adjacent_exchange σ τ hd 0 0 v.K v.g w
        hprev.1 (by simpa using hcur.2.1) hcur.2.2.1 (by simpa using hprev.2.2.2)
      rw [chainBlock_zero,chainBlock_zero] at he
      rw [chainBlock_zero] at hx' hy'
      have hxy : x < y := by
        rw [hσ,mem_initialSegment] at hx
        rw [hτ,mem_compl,mem_initialSegment] at hy
        exact Fin.lt_def.mpr (hx.trans_le (not_lt.mp hy))
      apply Or.inr
      change chainPool σ τ v.K v.g (w-1) ∈ D
      rw [he]
      exact hD _ _ _ (h.resolve_left (by omega)) hx' hy' hxy
  have h := nested_from_steps (-(M : ℤ)) L (fun w => w = -(M : ℤ) ∨ P w) hnext
    z t hz.le hzt ht (Or.inr hp)
  exact h.resolve_left (by omega)

/-- The pure-rank expression of the cutoff mean needs only feasible
ranks and shiftedness of the actual family. -/
theorem actual_shifted_single_cutoff_mean {a : Parameters} (v : Split a) (hm : v.m ≤ a.n)
    (hK : v.K ≤ a.d) (D : Family a.n) (hD : Shifted D) (M L : ℕ)
    (hsize : ∀ z ∈ Ioc (-(M : ℤ)) (L : ℤ), 0 ≤ (v.K : ℤ)+z ∧ (v.K : ℤ)+z ≤ v.m ∧
      0 ≤ (v.g : ℤ)-z ∧ (v.g : ℤ)-z ≤ v.N) :
    let T (π : OrderPair v.m v.N) := lastPassing (-(M : ℤ)) L (fun z =>
      chainPool (π.1.toEmbedding.trans (rankPairInside v hm))
        (π.2.toEmbedding.trans (rankPairOutside v hm)) v.K v.g z ∈ D)
    (𝔼 π, (T π : ℝ)) =
      (∑ i ∈ range L, v.p D (i+1 : ℕ))-(∑ i ∈ range M, v.reject D i) := by
  exact actual_single_cutoff_mean v hm hK D M L hsize (actual_row_cutoff_nesting v hm D hD M L hsize)

end WindowTree
