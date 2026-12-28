module

public import Joined.Tree.RankRecurrence
public import Joined.Tree.RankTailInput

@[expose] public section

open Finset Window WindowRanks

namespace WindowTree

/-- The normalization at the central rank is positive whenever its
two slice sizes fit the ground-set parts. -/
theorem actual_central_rank_weight_pos {a : Parameters} (v : Split a)
    (hm : v.m ≤ a.n) (hK : v.K ≤ a.d) (hi : v.K ≤ v.m) (ho : v.g ≤ v.N) :
    0 < v.W 0 := by
  apply rank_weight_pos
  apply rank_nonempty_of_bounds hm hK
  · simp
  · simpa using hi
  · simp
  · simpa using ho

private theorem positive_clip_mass {a : Parameters} (v : Split a) (D : Family a.n)
    (L : ℕ) (hL : L ≤ v.g) :
    v.upper D 0 =
      (∑ i ∈ range L, v.W (i+1 : ℕ)*v.p D (i+1 : ℕ)) + v.upper D L := by
  let f (j : ℕ) := v.W j*v.p D j
  have h := sum_Ico_consecutive f (by omega : 1 ≤ L+1) (by omega : L+1 ≤ v.g+1)
  have hi (j : ℕ) : Ioc j v.g = Ico (j+1) (v.g+1) := by ext; simp
  have he : (∑ i ∈ range L, f (i+1)) = ∑ j ∈ Ico 1 (L+1), f j := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact sum_congr rfl (fun i _ => by rw [add_comm])
  rw [upper_eq_sum_nat_rank_mass, upper_eq_sum_nat_rank_mass, hi, hi]
  change (∑ j ∈ Ico 1 (v.g+1), f j) = (∑ i ∈ range L, f (i+1)) + ∑ j ∈ Ico (L+1) (v.g+1), f j
  rw [he, h]

/-- The normalized rank balance in §26.1 uses the actual acceptance,
rejection, and upper tail of the family. The two rejected bands are
disjoint and contained in the full lower missing mass. -/
theorem actual_clipped_rank_balance (a : Parameters) (K : ℕ) (D : Family a.n)
    (hD : Admissible a D) (hsize : (block a K).card ≤ D.card)
    (L M k : ℕ) (hM : M ≤ k) (hk : k ≤ K) :
    let v := Split.pure a K
    0 < v.W 0 → L ≤ v.g →
    (∑ i ∈ range M, (v.W (-(i : ℤ))/v.W 0)*v.reject D i) +
      (∑ i ∈ Icc M k, (v.W (-(i : ℤ))/v.W 0)*v.reject D i) ≤
    (∑ i ∈ range L, (v.W (i+1 : ℕ)/v.W 0)*v.p D (i+1 : ℕ)) + v.upper D L/v.W 0 := by
  intro v h₀ hL
  have hsub : D ⊆ slice a.n a.d := fun X hX => mem_slice.mpr (hD.1 X hX)
  have hbound := lowerMissing_le_upper a K D hsub hsize
  change v.lowerMissing D 0 ≤ v.upper D 0 at hbound
  have he := positive_clip_mass v D L hL
  rw [lowerMissing_eq_sum_rank_mass,he] at hbound
  have hdis : Disjoint (range M) (Icc M k) := disjoint_left.mpr fun i hi hj =>
    (not_lt_of_ge (mem_Icc.mp hj).1) (mem_range.mp hi)
  have hu : range M ∪ Icc M k ⊆ Icc 0 v.K := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact mem_Icc.mpr ⟨Nat.zero_le _,(mem_range.mp hi).le.trans (hM.trans hk)⟩
    · exact mem_Icc.mpr ⟨Nat.zero_le _,(mem_Icc.mp hi).2.trans hk⟩
  let f (i : ℕ) := v.W (-(i : ℤ))*v.reject D i
  have hlo : (∑ i ∈ range M, f i)+(∑ i ∈ Icc M k, f i) ≤ ∑ i ∈ Icc 0 v.K, f i := by
    rw [← sum_union hdis]
    exact sum_le_sum_of_subset_of_nonneg hu
      (fun i _ _ => by unfold f Split.W Split.reject; positivity)
  have h := div_le_div_of_nonneg_right (hlo.trans hbound) h₀.le
  simp only [add_div,sum_div] at h
  simpa only [div_mul_eq_mul_div] using h

end WindowTree

namespace WindowTree

/-- The pointwise positive tail supplies the first weighted rank
moment used by the mass-balance recurrence, with uniform constants. -/
theorem actual_positive_rank_moment {a : Parameters} (v : Split a) (D : Family a.n)
    (L p : ℕ) (s C : ℝ) (hs : 1 ≤ s) (hC : 0 ≤ C) (hp : 3 ≤ p)
    (htail : ∀ j : ℕ, 1 ≤ j → j ≤ L → v.p D j ≤ C*(s/j)^p) :
    (∑ i ∈ range L, ((i+1 : ℕ) : ℝ)*v.p D (i+1 : ℕ)) ≤ 4*(1+C)*s^2 := by
  let t := ⌈s⌉₊
  have ht : s ≤ t := Nat.le_ceil _
  have ht' : (t : ℝ) ≤ 2*s := by
    have := Nat.ceil_lt_add_one (show 0 ≤ s by linarith)
    dsimp [t]
    linarith
  have htp : 0 < t := by exact_mod_cast (show (0 : ℝ) < t by linarith)
  have hunit (j : ℕ) : v.p D j ≤ 1 := by
    unfold Split.p
    exact div_le_one_of_le₀ (by exact_mod_cast card_le_card inter_subset_left) (by positivity)
  have h := weighted_rejection_moment t L 2 p htp le_rfl hp (fun j => v.p D j) C 0 hC le_rfl
    (fun j _ _ => hunit j) (fun j hj hL => by
      rw [zero_div,add_zero]
      refine (htail j hj hL).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hC)
      exact div_le_div_of_nonneg_right ht (by positivity))
  simp only [Nat.reduceSubDiff, pow_one,zero_mul,add_zero] at h
  exact h.trans (by
    have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg t) ht' 2)
      (show 0 ≤ 1+C by linarith)
    linarith only [hu])

/-- The actual finite rank recurrence of §26.1 from the clipped tree
mean and local comparisons of the rank weights. -/
theorem actual_rank_rejection_recurrence (a : Parameters) (K : ℕ) (D : Family a.n)
    (hD : Admissible a D) (hshift : Shifted D) (hsize : (block a K).card ≤ D.card)
    (q k L p : ℕ) (h2M : 2*(4*q*L) ≤ k) (hk : k ≤ K)
    (s H A γ C : ℝ) (hs : 1 ≤ s) (hH : 0 ≤ H) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hp : 3 ≤ p) :
    let v := Split.pure a K
    v.m ≤ a.n → v.K ≤ a.d → v.K ≤ v.m → 0 < v.g → L ≤ v.g →
    (v.rank 0).Nonempty → (v.rank (-(k : ℤ))).Nonempty →
    (∀ j ∈ Ioc 0 L, v.W (j : ℤ)/v.W 0 ≤ 1+H*j) →
    (∀ j ∈ range (4*q*L), 1-H*j ≤ v.W (-(j : ℤ))/v.W 0) →
    (∀ j ∈ Icc (4*q*L) k, 1/2 ≤ v.W (-(j : ℤ))/v.W 0) →
    v.upper D L ≤ C*v.W 0*s*(s/L)^p →
    (∀ j : ℕ, 1 ≤ j → j ≤ L → v.p D j ≤ C*(s/j)^p) →
    (∑ i ∈ range L, v.p D (i+1 : ℕ))-(∑ i ∈ range (4*q*L), v.reject D i) ≤
      A*(1+H*s^2)+γ*k*v.reject D L →
    (k : ℝ)*v.reject D k ≤ 4*(A+4*(1+C)+C)*(1+H*s^2+s*(s/L)^p) +
      4*γ*k*v.reject D L + 4*H*(∑ i ∈ range (4*q*L), (i : ℝ)*v.reject D i) := by
  intro v hm hK hKm hg hL h₀ hRank hpositive hnegative htail hU hpoint htree
  have hw := rank_weight_pos h₀
  have hU' : v.upper D L/v.W 0 ≤ C*s*(s/L)^p := by
    apply (div_le_iff₀ hw).mpr
    linear_combination hU
  have hpos := actual_positive_rank_moment v D L p s C hs hC hp hpoint
  have hpos' : H*(∑ i ∈ range L, ((i+1 : ℕ) : ℝ)*v.p D (i+1 : ℕ)) ≤ 4*(1+C)*(1+H*s^2) := by
    have h := mul_le_mul_of_nonneg_left hpos hH
    nlinarith only [h,hC]
  exact rank_rejection_recurrence_at q k L h2M s H A γ C (4*(1+C))
    (by linarith) hH hA (by positivity) hC (fun j => v.W j/v.W 0) (fun j => v.W (-(j : ℤ))/v.W 0)
    (fun j => v.p D j) (v.reject D) (v.upper D L/v.W 0) p
    (fun i _ => by unfold Split.p; positivity)
    (fun i _ => by unfold Split.reject; positivity)
    (by unfold Split.reject; positivity)
    (fun i hi => by
      have hh := hpositive (i+1) (mem_Ioc.mpr ⟨by omega,Nat.succ_le_of_lt (mem_range.mp hi)⟩)
      push_cast at hh ⊢
      exact hh)
    hnegative htail
    (fun j hj => negative_rejection_antitone v D hshift hm hK hKm hg (mem_Icc.mp hj).2 hRank)
    (actual_clipped_rank_balance a K D hD hsize L (4*q*L) k (by omega) hk hw hL)
    hU' (by simpa only [Nat.cast_add,Nat.cast_one] using hpos') htree

end WindowTree
