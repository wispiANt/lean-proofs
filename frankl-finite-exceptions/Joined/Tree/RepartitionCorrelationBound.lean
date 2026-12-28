module

public import Joined.Tree.RepartitionFullCorrelation

@[expose] public section

universe u v

open Finset Last.Lev WindowSlices
open scoped BigOperators

namespace WindowTree

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private theorem product_slice_correlation_square (I : Finset α) (J : Finset β) (k l : ℕ)
    (f g : Finset α → Finset β → ℝ) :
    (𝔼 X ∈ I.powersetCard k, 𝔼 Y ∈ J.powersetCard l, f X Y*g X Y)^2 ≤
      poolSquareMean I J k l f*poolSquareMean I J k l g := by
  simp only [poolSquareMean,← expect_product']
  exact expect_mul_sq_le_sq_mul_sq _ (fun xy : Finset α × Finset β => f xy.1 xy.2)
    (fun xy => g xy.1 xy.2)

private theorem absolute_bidegree_correlations (I : Finset α) (J : Finset β) (k l : ℕ)
    (R : Finset (ℕ × ℕ)) (f g : Finset α → Finset β → ℝ) :
    (∑ d ∈ R, |𝔼 X ∈ I.powersetCard k, 𝔼 Y ∈ J.powersetCard l,
      productLevel I J k l d.1 d.2 f X Y*productLevel I J k l d.1 d.2 g X Y|) ≤
      Real.sqrt ((∑ d ∈ R, poolSquareMean I J k l (productLevel I J k l d.1 d.2 f))*
        (∑ d ∈ R, poolSquareMean I J k l (productLevel I J k l d.1 d.2 g))) := by
  let F (d : ℕ × ℕ) := productLevel I J k l d.1 d.2 f
  let G (d : ℕ × ℕ) := productLevel I J k l d.1 d.2 g
  let c (d : ℕ × ℕ) := 𝔼 X ∈ I.powersetCard k, 𝔼 Y ∈ J.powersetCard l, F d X Y*G d X Y
  have hn (f : Finset α → Finset β → ℝ) : 0 ≤ poolSquareMean I J k l f :=
    expect_nonneg fun X _ => expect_nonneg fun Y _ => sq_nonneg _
  apply (Real.le_sqrt (sum_nonneg fun d _ => abs_nonneg (c d))
    (mul_nonneg (sum_nonneg fun d _ => hn (F d)) (sum_nonneg fun d _ => hn (G d)))).mpr
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul R (fun d _ => hn (F d)) (fun d _ => hn (G d))
    (fun d _ => by rw [sq_abs]; exact product_slice_correlation_square I J k l (F d) (G d))

/-- Explicit correlation bound split into the constant, linear and
higher-degree terms. The contraction of the higher degrees is
the reciprocal square of the number of descendant rows. -/
theorem repartition_correlation_low_high {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (J : Finset β) (k l a : ℕ)
    (hk : 0 < k) (hl : 0 < l) (hI : 2*k ≤ I.card) (hJ : 2*l ≤ J.card)
    (f g : Finset α → Finset β → ℝ) :
    |(𝔼 X ∈ I.powersetCard k, 𝔼 Y ∈ J.powersetCard l, f X Y*repartitionProductPower I J k l a g X Y)-
      productMean I J k l f*productMean I J k l g| ≤
      (1/2 : ℝ)^a*Real.sqrt (lowPositiveEnergy I J k l 1 f*lowPositiveEnergy I J k l 1 g)+
      (1/4 : ℝ)^a*Real.sqrt
        (poolSquareMean I J k l (fun X Y => f X Y-productMean I J k l f)*
          poolSquareMean I J k l (fun X Y => g X Y-productMean I J k l g)) := by
  let D := range (k+1) ×ˢ range (l+1)
  let S := positiveLevels k l
  let R := S.filter (fun d => d.1+d.2 ≤ 1)
  let T := S.filter (fun d => ¬d.1+d.2 ≤ 1)
  let F (d : ℕ × ℕ) := productLevel I J k l d.1 d.2 f
  let G (d : ℕ × ℕ) := productLevel I J k l d.1 d.2 g
  let c (d : ℕ × ℕ) := 𝔼 X ∈ I.powersetCard k, 𝔼 Y ∈ J.powersetCard l, F d X Y*G d X Y
  let W (d : ℕ × ℕ) := (inclusionWeight I.card k (2*k) d.1*inclusionWeight J.card l (2*l) d.2)^a
  have hzero : W (0,0)*c (0,0) = productMean I J k l f*productMean I J k l g := by
    have hnI := powersetCard_nonempty.mpr (show k ≤ I.card by omega)
    have hnJ := powersetCard_nonempty.mpr (show l ≤ J.card by omega)
    have hc : c (0,0) = productMean I J k l f*productMean I J k l g := by
      dsimp only [c,F,G,productMean]
      rw [expect_congr rfl (fun X hx => expect_congr rfl (fun Y hy => by
        rw [productLevel_zero_mean f hx hy,productLevel_zero_mean g hx hy])),
        expect_const hnJ,expect_const hnI]
    rw [hc]
    simp [W,inclusionWeight]
  have he : (∑ d ∈ D, W d*c d)-productMean I J k l f*productMean I J k l g = ∑ d ∈ S, W d*c d := by
    have h := sum_erase_add (s := D) (f := fun d => W d*c d) (a := (0,0)) (by simp [D])
    change (∑ d ∈ S, W d*c d)+W (0,0)*c (0,0) = _ at h
    rw [hzero] at h
    linarith only [h]
  have hW (d : ℕ × ℕ) : W d ≤ ((1/2 : ℝ)^(d.1+d.2))^a := by
    have hi := inclusion_multiplier_le (i := d.1) (by omega : k ≤ 2*k) hI
    have hj := inclusion_multiplier_le (i := d.2) (by omega : l ≤ 2*l) hJ
    have hi' : (k : ℝ)/((2*k : ℕ) : ℝ) = 1/2 := by push_cast; field_simp
    have hj' : (l : ℝ)/((2*l : ℕ) : ℝ) = 1/2 := by push_cast; field_simp
    rw [hi'] at hi
    rw [hj'] at hj
    rw [pow_add]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul hi hj (by positivity) (by positivity)) a
  have hopen (d : ℕ × ℕ) (h : d ∈ S) : 1 ≤ d.1+d.2 := by
    by_contra! hh
    exact (mem_erase.mp h).1 (Prod.ext (by omega) (by omega))
  have hpart (Q : Finset (ℕ × ℕ)) (v : ℕ)
      (hQ : ∀ d ∈ Q, v ≤ d.1+d.2) :
      (∑ d ∈ Q, W d*|c d|) ≤
        ((1/2 : ℝ)^v)^a*Real.sqrt ((∑ d ∈ Q, poolSquareMean I J k l (F d))*
          (∑ d ∈ Q, poolSquareMean I J k l (G d))) := by
    calc
      _ ≤ ∑ d ∈ Q, ((1/2 : ℝ)^v)^a * |c d| := by
        refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_right ((hW d).trans ?_) (abs_nonneg _)
        exact pow_le_pow_left₀ (by positivity)
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hQ d hd)) a
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (absolute_bidegree_correlations I J k l Q f g) (by positivity)
  have hener (f : Finset α → Finset β → ℝ) :
      (∑ d ∈ T, poolSquareMean I J k l (productLevel I J k l d.1 d.2 f)) ≤
        poolSquareMean I J k l (fun X Y => f X Y-productMean I J k l f) := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ =>
      expect_nonneg fun X _ => expect_nonneg fun Y _ => sq_nonneg _)).trans_eq ?_
    change (∑ d ∈ S, poolSquareMean I J k l (productLevel I J k l d.1 d.2 f)) = _
    rw [← bidegree_square_sum I J k l S _ (fun d _ => productLevel_degree I J k l d.1 d.2 f)]
    exact expect_congr rfl fun X hx => expect_congr rfl fun Y hy =>
      congrArg (fun z : ℝ => z^2) (productLevel_sum_positive f hx hy)
  rw [repartition_full_correlation hI hJ]
  change |(∑ d ∈ D, W d*c d)-_| ≤ _
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hn (d : ℕ × ℕ) : 0 ≤ W d := by unfold W inclusionWeight; positivity
  simp only [abs_mul,abs_of_nonneg (hn _)]
  rw [← sum_filter_add_sum_filter_not S (fun d => d.1+d.2 ≤ 1)]
  have hRL := hpart R 1 (fun d hd => hopen d (mem_filter.mp hd).1)
  have hTH := hpart T 2 (fun d hd => by have := (mem_filter.mp hd).2; omega)
  change (∑ d ∈ R, W d*|c d|)+(∑ d ∈ T, W d*|c d|) ≤ _
  refine add_le_add (by simpa only [pow_one,lowPositiveEnergy,R,F,G,S] using hRL) (hTH.trans ?_)
  rw [show (1/2 : ℝ)^2 = 1/4 by norm_num]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul (hener f) (hener g) ?_ ?_)) (by positivity)
  · exact sum_nonneg fun d _ => expect_nonneg fun X _ => expect_nonneg fun Y _ => sq_nonneg _
  · exact expect_nonneg fun X _ => expect_nonneg fun Y _ => sq_nonneg _

end WindowTree
