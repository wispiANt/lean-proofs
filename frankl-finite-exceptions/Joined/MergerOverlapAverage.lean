module

public import Joined.GroupOverlapOperator
public import Joined.MergerOrderLaw

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowRanks

private theorem overlap_fiber_card {m b j : ℕ} {X X' : Row m} (h : X.card = X'.card) :
    (overlapSlice X b j).card = (overlapSlice X' b j).card := by
  obtain ⟨e, he⟩ := WindowTree.relabel_row h
  have he' : X.map e.toEmbedding = X' := by
    rw [map_eq_image]
    exact he
  refine Finset.card_bijective (fun Y : Row m => Y.map e.toEmbedding)
    (Equiv.finsetCongr e).bijective fun Y => ?_
  simp [overlapSlice, slice, mem_powersetCard, ← he', ← map_inter]

set_option maxHeartbeats 600000 in
/-- Disintegrate a fixed-overlap pair by its first row.
The constant-fiber argument is adapted from earlier work on this problem. -/
theorem merger_overlap_pair_expectation {m a b j : ℕ} (ha : a ≤ m)
    (F : Row m × Row m → ℝ) :
    (𝔼 P ∈ (slice m a ×ˢ slice m b).filter (fun P => (P.1 ∩ P.2).card = j), F P) =
      𝔼 X ∈ slice m a, 𝔼 Y ∈ overlapSlice X b j, F (X,Y) := by
  classical
  obtain ⟨X₀,hX₀⟩ : (slice m a).Nonempty := powersetCard_nonempty.mpr (by simpa using ha)
  let P := (slice m a ×ˢ slice m b).filter (fun P => (P.1 ∩ P.2).card = j)
  let c := (overlapSlice X₀ b j).card
  have hcard (X : Row m) (hx : X ∈ slice m a) : (overlapSlice X b j).card = c :=
    overlap_fiber_card ((mem_powersetCard.mp hx).2.trans (mem_powersetCard.mp hX₀).2.symm)
  have hs {V : Type} [AddCommMonoid V] (f : Row m × Row m → V) :
      (∑ p ∈ P, f p) = ∑ X ∈ slice m a, ∑ Y ∈ overlapSlice X b j, f (X,Y) := by
    dsimp only [P]
    rw [sum_filter,sum_product]
    exact sum_congr rfl fun X _ => by rw [overlapSlice,sum_filter]
  have hP : P.card = (slice m a).card * c := by
    rw [card_eq_sum_ones, hs (fun _ => (1 : ℕ))]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    change (∑ X ∈ slice m a, (overlapSlice X b j).card) = _
    rw [sum_congr rfl hcard,sum_const]
    exact nsmul_eq_mul _ _
  simp only [expect_eq_sum_div_card]
  change (∑ p ∈ P, F p) / (P.card : ℝ) =
    (∑ X ∈ slice m a, (∑ Y ∈ overlapSlice X b j, F (X,Y)) /
      ((overlapSlice X b j).card : ℝ)) / ((slice m a).card : ℝ)
  rw [hP,hs F,Nat.cast_mul,mul_comm (↑((slice m a).card) : ℝ),← div_div,sum_div]
  apply congrArg (fun x : ℝ => x / ((slice m a).card : ℝ))
  exact sum_congr rfl fun X hx => by rw [hcard X hx]

private theorem l2_sqrt_expect {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ) :
    lNorm S 2 f = Real.sqrt (𝔼 x ∈ S, (f x)^2) := by
  simp only [lNorm,Real.sqrt_eq_rpow,Real.rpow_two,sq_abs,expect_eq_sum_div_card,expectation]

private theorem expect_mul_abs_le {Ω : Type*} (S : Finset Ω) (f g : Ω → ℝ) :
    |𝔼 x ∈ S, f x * g x| ≤ Real.sqrt (𝔼 x ∈ S, (f x)^2) *
      Real.sqrt (𝔼 x ∈ S, (g x)^2) := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt,Real.sq_sqrt]
  · exact expect_mul_sq_le_sq_mul_sq S f g
  all_goals exact expect_nonneg fun _ _ => sq_nonneg _

/-- Averaging the inside one-overlap estimate over a second coupled
part retains the product of the marginal square norms. -/
theorem merger_overlap_average_l2 {Ω : Type*} {m a b : ℕ}
    (S : Finset Ω) (ha : a ≤ m) (L : ℝ) (hL : 0 ≤ L)
    (hOp : ∀ g : Row m → ℝ,
      lNorm (slice m a) 2 (fun X => expectation (overlapSlice X b 1) g -
        expectation (overlapSlice X b 0) g) ≤ L * lNorm (slice m b) 2 g)
    (f g : Ω → Row m → ℝ) :
    let P j := (slice m a ×ˢ slice m b).filter (fun p => (p.1 ∩ p.2).card = j)
    |𝔼 y ∈ S, ((𝔼 p ∈ P 1, f y p.1 * g y p.2) - (𝔼 p ∈ P 0, f y p.1 * g y p.2))| ≤
      L * Real.sqrt (𝔼 y ∈ S, (𝔼 X ∈ slice m a, (f y X)^2)) *
        Real.sqrt (𝔼 y ∈ S, (𝔼 Y ∈ slice m b, (g y Y)^2)) := by
  intro P
  let F y := Real.sqrt (𝔼 X ∈ slice m a, (f y X)^2)
  let G y := Real.sqrt (𝔼 Y ∈ slice m b, (g y Y)^2)
  have hd (y : Ω) :
      |(𝔼 p ∈ P 1, f y p.1 * g y p.2) - (𝔼 p ∈ P 0, f y p.1 * g y p.2)| ≤
        L * (F y * G y) := by
    simp only [P, merger_overlap_pair_expectation ha, ← mul_expect,
      ← expect_sub_distrib, ← mul_sub]
    let H (X : Row m) := (𝔼 Y ∈ overlapSlice X b 1, g y Y) -
      (𝔼 Y ∈ overlapSlice X b 0, g y Y)
    have h := hOp (g y)
    simp only [l2_sqrt_expect] at h
    simp_rw [Window.expectation, ← expect_eq_sum_div_card] at h
    change Real.sqrt (𝔼 X ∈ slice m a, (H X)^2) ≤ L * G y at h
    calc
      _ ≤ F y * Real.sqrt (𝔼 X ∈ slice m a, (H X)^2) := expect_mul_abs_le _ _ _
      _ ≤ F y * (L * G y) := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hf (y : Ω) : (F y)^2 = 𝔼 X ∈ slice m a, (f y X)^2 :=
    Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)
  have hg (y : Ω) : (G y)^2 = 𝔼 X ∈ slice m b, (g y X)^2 :=
    Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)
  have hCS := (le_abs_self (𝔼 y ∈ S, F y * G y)).trans (expect_mul_abs_le S F G)
  simp only [hf,hg] at hCS
  calc
    _ ≤ (𝔼 y ∈ S, |(𝔼 p ∈ P 1, f y p.1 * g y p.2) - (𝔼 p ∈ P 0, f y p.1 * g y p.2)|) :=
      abs_expect_le _ _
    _ ≤ (𝔼 y ∈ S, L * (F y * G y)) := expect_le_expect fun y _ => hd y
    _ = L * (𝔼 y ∈ S, F y * G y) := by rw [mul_expect]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hCS hL

protected theorem overlap_marginals {m a b j : ℕ}
    (h : ((slice m a ×ˢ slice m b).filter (fun p => (p.1 ∩ p.2).card = j)).Nonempty) :
    let P := (slice m a ×ˢ slice m b).filter (fun p => (p.1 ∩ p.2).card = j)
    (∀ f : Row m → ℝ, (𝔼 p ∈ P, f p.1) = 𝔼 X ∈ slice m a, f X) ∧
    (∀ g : Row m → ℝ, (𝔼 p ∈ P, g p.2) = 𝔼 Y ∈ slice m b, g Y) := by
  intro P
  obtain ⟨⟨A,B⟩,hp⟩ := h
  obtain ⟨hAB,hi⟩ := mem_filter.mp hp
  obtain ⟨hA,hB⟩ := mem_product.mp hAB
  constructor
  · intro f
    rw [← WindowTree.uniform_permuted_occupancy_pair hA hB hi (fun p => f p.1)]
    exact WindowTree.uniform_permuted_row hA f
  · intro g
    rw [← WindowTree.uniform_permuted_occupancy_pair hA hB hi (fun p => g p.2)]
    exact WindowTree.uniform_permuted_row hB g

protected theorem overlap_disjoint_nonempty {m a b : ℕ} (h : a+b ≤ m) :
    ((slice m a ×ˢ slice m b).filter (fun p => (p.1 ∩ p.2).card = 0)).Nonempty := by
  by_contra hn
  have H := ordered_disjoint_blocks_law le_rfl h (fun _ => (1 : ℝ))
  rw [not_nonempty_iff_eq_empty.mp hn, expect_empty, Fintype.expect_const] at H
  norm_num at H

protected theorem overlap_one_nonempty {m a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a-1+b ≤ m) :
    ((slice m a ×ˢ slice m b).filter (fun p => (p.1 ∩ p.2).card = 1)).Nonempty := by
  by_contra hn
  have H := ordered_one_overlap_blocks_law ha hb h (fun _ => (1 : ℝ))
  rw [not_nonempty_iff_eq_empty.mp hn, expect_empty, Fintype.expect_const] at H
  norm_num at H

/-- In the actual product of an inside overlap law and an outside
disjoint law, bounded tests pay only their marginal survival variances. -/
theorem merger_overlap_product_l2 {m N a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hm : a+b ≤ m) (hN : c+d ≤ N)
    (L : ℝ) (hL : 0 ≤ L)
    (hOp : ∀ g : Row m → ℝ,
      lNorm (slice m a) 2 (fun X => expectation (overlapSlice X b 1) g -
        expectation (overlapSlice X b 0) g) ≤ L * lNorm (slice m b) 2 g)
    (f g : Row m × Row N → ℝ)
    (hf : ∀ X ∈ slice m a ×ˢ slice N c, f X ∈ Set.Icc 0 1)
    (hg : ∀ Y ∈ slice m b ×ˢ slice N d, g Y ∈ Set.Icc 0 1) :
    let P j := (slice m a ×ˢ slice m b).filter (fun p => (p.1 ∩ p.2).card = j)
    let Q := (slice N c ×ˢ slice N d).filter (fun q => (q.1 ∩ q.2).card = 0)
    let u := expectation (slice m a ×ˢ slice N c) f
    let v := expectation (slice m b ×ˢ slice N d) g
    |(𝔼 p ∈ P 0, 𝔼 q ∈ Q, f (p.1,q.1) * g (p.2,q.2)) -
      (𝔼 p ∈ P 1, 𝔼 q ∈ Q, f (p.1,q.1) * g (p.2,q.2))| ≤
      L * (Real.sqrt (u * (1-u)) * Real.sqrt (v * (1-v))) := by
  intro P Q u v
  have hP₀ := WindowRanks.overlap_disjoint_nonempty hm
  have hP₁ := WindowRanks.overlap_one_nonempty ha hb (by omega : a-1+b ≤ m)
  have hQ := WindowRanks.overlap_disjoint_nonempty hN
  have hCenter (q : Row N × Row N) :
      (𝔼 p ∈ P 1, f (p.1,q.1) * g (p.2,q.2)) -
          (𝔼 p ∈ P 0, f (p.1,q.1) * g (p.2,q.2)) =
        (𝔼 p ∈ P 1, (f (p.1,q.1)-u) * (g (p.2,q.2)-v)) -
          (𝔼 p ∈ P 0, (f (p.1,q.1)-u) * (g (p.2,q.2)-v)) := by
    have he (j : ℕ) (hj : (P j).Nonempty) :
        (𝔼 p ∈ P j, (f (p.1,q.1)-u) * (g (p.2,q.2)-v)) =
          (𝔼 p ∈ P j, f (p.1,q.1) * g (p.2,q.2)) -
            v * (𝔼 X ∈ slice m a, f (X,q.1)) -
            u * (𝔼 Y ∈ slice m b, g (Y,q.2)) + u*v := by
      simp only [sub_mul,mul_sub,expect_sub_distrib,← mul_expect,← expect_mul,expect_const hj]
      rw [(WindowRanks.overlap_marginals hj).1 (fun X => f (X,q.1)),
        (WindowRanks.overlap_marginals hj).2 (fun Y => g (Y,q.2))]
      ring
    rw [he 0 hP₀,he 1 hP₁]
    ring
  have H := merger_overlap_average_l2 Q (by omega : a ≤ m) L hL hOp
    (fun q X => f (X,q.1)-u) (fun q Y => g (Y,q.2)-v)
  dsimp only at H
  simp_rw [expect_comm (P 0) Q, expect_comm (P 1) Q]
  rw [abs_sub_comm,← expect_sub_distrib]
  simp_rw [hCenter]
  have hF : Real.sqrt (𝔼 q ∈ Q, (𝔼 X ∈ slice m a, (f (X,q.1)-u)^2)) ≤
      Real.sqrt (u*(1-u)) := by
    rw [(WindowRanks.overlap_marginals hQ).1 (fun Z => 𝔼 X ∈ slice m a, (f (X,Z)-u)^2),
      expect_comm (slice N c) (slice m a),
      ← expect_product (s := slice m a) (t := slice N c) (f := fun Z => (f Z-u)^2)]
    have h := merger_bounded_test_centered_l2 _ (nonempty_product.mpr
      ⟨powersetCard_nonempty.mpr (by simpa using (by omega : a ≤ m)),
       powersetCard_nonempty.mpr (by simpa using (by omega : c ≤ N))⟩) f hf
    dsimp only at h
    exact Real.sqrt_le_sqrt (by
      simpa only [u,slice,l2_sqrt_expect,Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)] using h)
  have hG : Real.sqrt (𝔼 q ∈ Q, (𝔼 Y ∈ slice m b, (g (Y,q.2)-v)^2)) ≤
      Real.sqrt (v*(1-v)) := by
    rw [(WindowRanks.overlap_marginals hQ).2 (fun Z => 𝔼 Y ∈ slice m b, (g (Y,Z)-v)^2),
      expect_comm (slice N d) (slice m b),
      ← expect_product (s := slice m b) (t := slice N d) (f := fun Z => (g Z-v)^2)]
    have h := merger_bounded_test_centered_l2 _ (nonempty_product.mpr
      ⟨powersetCard_nonempty.mpr (by simpa using (by omega : b ≤ m)),
       powersetCard_nonempty.mpr (by simpa using (by omega : d ≤ N))⟩) g hg
    dsimp only at h
    exact Real.sqrt_le_sqrt (by
      simpa only [v,slice,l2_sqrt_expect,Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)] using h)
  refine H.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hF hG (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hL

end WindowRanks
