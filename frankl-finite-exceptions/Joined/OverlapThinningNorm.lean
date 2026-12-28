module

public import Joined.OverlapCube
public import Joined.OverlapSpectral
public import Joined.OverlapSubmarkov
public import Joined.OverlapThinning

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

private theorem bit_thin_row_le_one {m k : ℕ} (x : Fin m → Bool) :
    (∑ Y : Finset (Fin m), bitThinWeight k x Y) ≤ 1 := by
  classical
  unfold bitThinWeight
  rw [← sum_filter]
  have he : (univ.filter fun Y : Finset (Fin m) => Y ⊆ bitFieldSupport x ∧ Y.card = k) =
      (bitFieldSupport x).powersetCard k := by ext Y; simp
  rw [he,sum_const,nsmul_eq_mul,card_powersetCard]
  by_cases h : (bitFieldSupport x).card.choose k = 0
  · simp [h]
  · have h' : ((bitFieldSupport x).card.choose k : ℝ) ≠ 0 := by exact_mod_cast h
    rw [mul_one_div,div_self h']

private theorem cubeWeight_map {m : ℕ} (a : ℝ) (e : Equiv.Perm (Fin m))
    (x : Fin m → Bool) : bitCubeWeight a (bitPerm e x) = bitCubeWeight a x := by
  unfold bitCubeWeight
  rw [← Equiv.prod_comp e (fun i => bernoulliWeight a (bitPerm e x i))]
  simp

private theorem cubeWeight_nonneg' {m : ℕ} (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (x : Fin m → Bool) : 0 ≤ bitCubeWeight a x := by
  apply prod_nonneg
  intro i _
  cases x i <;> simp [bernoulliWeight] <;> linarith

private theorem cubeWeight_sum {m : ℕ} (a : ℝ) :
    (∑ x : Fin m → Bool, bitCubeWeight a x) = 1 := by
  unfold bitCubeWeight
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => bernoulliWeight a b)]
  simp [Fintype.sum_bool,bernoulliWeight]

/-- The uniform rank distribution, extended by zero off the rank slice. -/
noncomputable def uniformRankWeight (m k : ℕ) (Y : Finset (Fin m)) : ℝ :=
  if Y.card = k then 1/(m.choose k : ℝ) else 0

/-- The output marginal of a thinned Bernoulli field is dominated by the
uniform rank distribution. Shortage is represented by missing row mass. -/
theorem thinning_marginal_le_uniform {m k : ℕ} {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (Y : Finset (Fin m)) :
    (∑ x, bitCubeWeight a x * bitThinWeight k x Y) ≤ uniformRankWeight m k Y := by
  classical
  let C (Y : Finset (Fin m)) := ∑ x, bitCubeWeight a x * bitThinWeight k x Y
  by_cases hY : Y.card = k
  · let S := (univ : Finset (Fin m)).powersetCard k
    have hY' : Y ∈ S := mem_powersetCard.mpr ⟨subset_univ _,hY⟩
    have hk : k ≤ m := by simpa [← hY] using card_le_univ Y
    have hN : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hk
    have hconst (X : Finset (Fin m)) (hx : X ∈ S) : C X = C Y := by
      obtain ⟨e, he, _⟩ := slice_pair_orbit (Y := (∅ : Finset (Fin m))) (Y' := ∅)
        (hY.trans (mem_powersetCard.mp hx).2.symm) rfl (by simp)
      unfold C
      rw [← he, ← Equiv.sum_comp (bitPerm e) (fun x => bitCubeWeight a x *
        bitThinWeight k x (Y.map e.toEmbedding))]
      simp [cubeWeight_map,bitThinWeight_map]
    have hm : (∑ Z : Finset (Fin m), C Z) ≤ 1 := by
      unfold C
      rw [sum_comm, ← cubeWeight_sum (m := m) a]
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sum]
      exact mul_le_of_le_one_right (cubeWeight_nonneg' a ha ha' x) (bit_thin_row_le_one x)
    have hz (X : Finset (Fin m)) (hx : X ∉ S) : C X = 0 := by
      have hX : X.card ≠ k := fun h => hx (mem_powersetCard.mpr ⟨subset_univ _,h⟩)
      simp [C,bitThinWeight,hX]
    have hmass : (∑ Z : Finset (Fin m), C Z) = ∑ Z ∈ S, C Z := by
      symm
      exact sum_subset (subset_univ _) (fun X _ hx => hz X hx)
    rw [hmass, sum_congr rfl hconst, sum_const, nsmul_eq_mul, show S.card = m.choose k by simp [S]]
      at hm
    rw [uniformRankWeight, ite_eq_left hY, le_div_iff₀ hN]
    change C Y * (m.choose k : ℝ) ≤ 1
    simpa [mul_comm] using hm
  · simp [bitThinWeight,uniformRankWeight,hY]

/-- Uniform thinning contracts every (L^p) norm, allowing for shortage. -/
theorem bit_thinning_pnorm {m k : ℕ} {a p : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 1 ≤ p)
    (f : Finset (Fin m) → ℝ) :
    weightedPNorm (bitCubeWeight a) p (fun x => ∑ Y, bitThinWeight k x Y * f Y) ≤
      weightedPNorm (uniformRankWeight m k) p f := by
  refine weighted_submarkov_pnorm hp _ _ (cubeWeight_nonneg' a ha ha') _ ?_
    (bit_thin_row_le_one (k := k)) (thinning_marginal_le_uniform (k := k) ha ha') f
  intro x Y
  unfold bitThinWeight
  split_ifs <;> positivity

/-- The adjoint kernel for uniform thinning, with respect to the
Bernoulli weights and the uniform rank law. -/
noncomputable def bitThinAdjoint {m : ℕ} (a : ℝ) (k : ℕ) (Y : Finset (Fin m))
    (x : Fin m → Bool) : ℝ :=
  bitCubeWeight a x * bitThinWeight k x Y / uniformRankWeight m k Y

private theorem thin_adjoint_balance {m k : ℕ} (a : ℝ) (Y : Finset (Fin m))
    (x : Fin m → Bool) :
    uniformRankWeight m k Y * bitThinAdjoint a k Y x =
      bitCubeWeight a x * bitThinWeight k x Y := by
  unfold bitThinAdjoint
  by_cases hy : Y.card = k
  · have hk : k ≤ m := by simpa [← hy] using card_le_univ Y
    have hw : uniformRankWeight m k Y ≠ 0 := by
      rw [uniformRankWeight,ite_eq_left hy]
      exact one_div_ne_zero (by exact_mod_cast (Nat.choose_pos hk).ne')
    field_simp [hw]
  · simp [bitThinWeight,uniformRankWeight,hy]

/-- The adjoint thinning operator contracts every (L^p) norm as well. -/
theorem bit_thinning_adjoint_pnorm {m k : ℕ} {a p : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 1 ≤ p) (f : (Fin m → Bool) → ℝ) :
    weightedPNorm (uniformRankWeight m k) p (fun Y => ∑ x, bitThinAdjoint a k Y x * f x) ≤
      weightedPNorm (bitCubeWeight a) p f := by
  refine weighted_submarkov_pnorm hp _ _ ?_ _ ?_ ?_ ?_ f
  · intro Y
    unfold uniformRankWeight
    split_ifs <;> positivity
  · intro Y x
    unfold bitThinAdjoint
    refine div_nonneg (mul_nonneg (cubeWeight_nonneg' a ha ha' x) ?_) ?_
    · unfold bitThinWeight
      split_ifs <;> positivity
    · unfold uniformRankWeight
      split_ifs <;> positivity
  · intro Y
    simp only [bitThinAdjoint, ← sum_div]
    by_cases hy : Y.card = k
    · have hk : k ≤ m := by simpa [← hy] using card_le_univ Y
      have hw : 0 < uniformRankWeight m k Y := by
        rw [uniformRankWeight,ite_eq_left hy]
        exact one_div_pos.mpr (by exact_mod_cast Nat.choose_pos hk)
      exact (div_le_one hw).mpr (thinning_marginal_le_uniform ha ha' Y)
    · simp [uniformRankWeight,hy]
  · intro x
    simp only [thin_adjoint_balance, ← mul_sum]
    exact mul_le_of_le_one_right (cubeWeight_nonneg' a ha ha' x) (bit_thin_row_le_one x)

/-- The derivative on the thinned rows is the composition of thinning,
the bit-field derivative, and adjoint thinning. -/
theorem bit_thinning_slope_factor {m k l : ℕ} {a : ℝ} (b : ℝ)
    (ha : 0 < a) (ha' : a < 1) (X : Finset (Fin m))
    (f : Finset (Fin m) → ℝ) :
    (∑ Y, bitThinningSlope a b k l (X,Y) * f Y) / uniformRankWeight m k X =
      ∑ x, bitThinAdjoint a k X x *
        ((∑ y, bitFieldSlope a b x y * ∑ Y, bitThinWeight l y Y * f Y) / bitCubeWeight a x) := by
  have hμ (x : Fin m → Bool) : 0 < bitCubeWeight a x := by
    apply prod_pos
    intro i _
    cases x i <;> simp [bernoulliWeight] <;> linarith
  calc
    _ = (∑ x, ∑ y, ∑ Y, bitFieldSlope a b x y *
        (bitThinWeight k x X * bitThinWeight l y Y) * f Y) / uniformRankWeight m k X := by
      congr 1
      simp only [bitThinningSlope,Prod.fst,Prod.snd,sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_comm
    _ = _ := by
      rw [sum_div]
      refine sum_congr rfl fun x _ => ?_
      unfold bitThinAdjoint
      have he (y : Fin m → Bool) (Y : Finset (Fin m)) :
          bitFieldSlope a b x y * (bitThinWeight k x X * bitThinWeight l y Y) * f Y =
          bitThinWeight k x X * (bitFieldSlope a b x y * (bitThinWeight l y Y * f Y)) := by ring
      simp_rw [he, ← mul_sum]
      field_simp [(hμ x).ne']
      <;> ring

/-- The dimension-independent higher-norm estimate for the derivative
after thinning, before subtracting the derivative of the success mass. -/
theorem bit_thinning_derivative_gain {m k l : ℕ} {a b : ℝ}
    (ha₀ : 1/16 ≤ a) (ha₁ : a ≤ 15/16) (hb₀ : 1/16 ≤ b) (hb₁ : b ≤ 15/16)
    (hρ : |bitCorrelation a b 0| ≤ 55/64) (f : Finset (Fin m) → ℝ) :
    weightedPNorm (uniformRankWeight m k) (256/127)
      (fun X => (∑ Y, bitThinningSlope a b k l (X,Y) * f Y) / uniformRankWeight m k X) ≤
        ((9/8 : ℝ) / (1-495/512)^2) *
          (weightedPNorm (uniformRankWeight m l) 2 f / (bitDeviation a * bitDeviation b)) := by
  let g (y : Fin m → Bool) := ∑ Y, bitThinWeight l y Y * f Y
  let h (x : Fin m → Bool) := (∑ y, bitFieldSlope a b x y * g y) / bitCubeWeight a x
  rw [show (fun X => (∑ Y, bitThinningSlope a b k l (X,Y) * f Y) / uniformRankWeight m k X) =
    fun X => ∑ x, bitThinAdjoint a k X x * h x from funext (fun X =>
      bit_thinning_slope_factor b (by linarith) (by linarith) X f)]
  have h₂ := bit_thinning_pnorm (m := m) (k := l) (a := b)
    (by linarith) (by linarith) (by norm_num : (1:ℝ) ≤ 2) f
  have hg : Real.sqrt (∑ y, bitCubeWeight b y * (g y)^2) ≤
      weightedPNorm (uniformRankWeight m l) 2 f := by
    rw [Real.sqrt_eq_rpow]
    simpa only [weightedPNorm,Real.rpow_two,sq_abs,g] using h₂
  have hpositive : 0 ≤ bitDeviation a * bitDeviation b := by unfold bitDeviation; positivity
  calc
    _ ≤ weightedPNorm (bitCubeWeight a) (256/127) h :=
      bit_thinning_adjoint_pnorm (by linarith) (by linarith) (by norm_num) h
    _ ≤ _ := (bit_field_slope_operator_gain ha₀ ha₁ hb₀ hb₁ hρ g).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg hpositive) (by positivity))

end WindowSlices
