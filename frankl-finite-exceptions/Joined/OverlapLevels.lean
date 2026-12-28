module

public import Joined.OverlapGain
public import Joined.OverlapWalsh

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

/-- Standardized centered monomials. -/
noncomputable def normalizedBitMonomial {n : ℕ} (p : ℝ) (S : Finset (Fin n))
    (x : Fin n → Bool) : ℝ :=
  bitMonomial p S x / (Real.sqrt (p*(1-p)))^S.card

private theorem diagonal_bit_weight {n : ℕ} (p : ℝ) (x y : Fin n → Bool) :
    (∏ i, jointBitWeight p p p (x i) (y i)) =
      if x = y then bitCubeWeight p x else 0 := by
  classical
  by_cases h : x = y
  · subst y
    simp only [ite_true,bitCubeWeight]
    exact prod_congr rfl fun i _ => by cases x i <;> simp [jointBitWeight,bernoulliWeight]
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! he
      exact h (funext he)
    refine prod_eq_zero (mem_univ i) ?_
    cases hx : x i <;> cases hy : y i <;> simp_all [jointBitWeight]

/-- Orthonormality of the standardized centered monomials, with respect
to the independent Bernoulli weights. -/
theorem normalized_bit_monomial_orthogonal {n : ℕ} (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (S T : Finset (Fin n)) :
    (∑ x : Fin n → Bool, bitCubeWeight p x * normalizedBitMonomial p S x *
      normalizedBitMonomial p T x) = if S = T then 1 else 0 := by
  classical
  let σ := Real.sqrt (p*(1-p))
  have hvar : 0 < p*(1-p) := mul_pos hp (sub_pos.mpr hp')
  have hσ : 0 < σ := Real.sqrt_pos.2 hvar
  have hσ2 : σ^2 = p*(1-p) := Real.sq_sqrt hvar.le
  have he := joint_bit_monomial (ι := Fin n) p p p S T
  have hr (x : Fin n → Bool) :
      (∑ y, (if x = y then bitCubeWeight p x else 0) *
        bitMonomial p S x * bitMonomial p T y) =
        bitCubeWeight p x * bitMonomial p S x * bitMonomial p T x := by
    simp [ite_mul]
  simp_rw [diagonal_bit_weight,hr] at he
  have hm : (∑ x : Fin n → Bool, bitCubeWeight p x * normalizedBitMonomial p S x *
      normalizedBitMonomial p T x) =
      (∑ x : Fin n → Bool, bitCubeWeight p x * bitMonomial p S x *
        bitMonomial p T x) / (σ^S.card * σ^T.card) := by
    rw [sum_div]
    exact sum_congr rfl fun x _ => by
      change bitCubeWeight p x * (bitMonomial p S x / σ^S.card) *
        (bitMonomial p T x / σ^T.card) = _
      field_simp [pow_ne_zero _ hσ.ne']
      <;> ring
  rw [hm, he]
  by_cases h : S = T
  · subst T
    simp only [ite_true]
    have hden : σ^S.card * σ^S.card = (p*(1-p))^S.card := by
      rw [← mul_pow, ← sq, hσ2]
    have he : p - p*p = p*(1-p) := by ring
    rw [hden, he, div_self (pow_ne_zero _ hvar.ne')]
  · simp [h]

/-- Coefficient of a standardized monomial in the weighted expansion. -/
noncomputable def normalizedBitCoefficient {n : ℕ} (p : ℝ)
    (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ x, bitCubeWeight p x * f x * normalizedBitMonomial p S x

theorem normalized_bit_cube_expansion {n : ℕ} (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    f x = ∑ S : Finset (Fin n), normalizedBitCoefficient p f S * normalizedBitMonomial p S x := by
  let σ := Real.sqrt (p*(1-p))
  have hvar : 0 < p*(1-p) := mul_pos hp (sub_pos.mpr hp')
  have hσ : 0 < σ := Real.sqrt_pos.2 hvar
  have hσ2 : σ^2 = p*(1-p) := Real.sq_sqrt hvar.le
  rw [bit_cube_expansion p hp hp' f x]
  refine sum_congr rfl fun S _ => ?_
  unfold normalizedBitCoefficient
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  have hdual : (∏ i ∈ S, dualBit p (y i)) =
      bitMonomial p S y / (p*(1-p))^S.card := by
    simp only [dualBit,prod_div_distrib,prod_const,bitMonomial]
  rw [hdual]
  dsimp only [normalizedBitMonomial]
  change _ = (bitCubeWeight p y * f y * (bitMonomial p S y / σ^S.card)) *
    (bitMonomial p S x / σ^S.card)
  rw [← hσ2, ← pow_mul, Nat.mul_comm 2 S.card, pow_mul, sq]
  field_simp [pow_ne_zero _ hσ.ne']
  <;> ring

/-- Finite Parseval identity for the standardized bit expansion. -/
theorem bit_cube_parseval {n : ℕ} (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (f : (Fin n → Bool) → ℝ) :
    (∑ x, bitCubeWeight p x * (f x)^2) =
      ∑ S : Finset (Fin n), (normalizedBitCoefficient p f S)^2 := by
  have hpoint (x : Fin n → Bool) : bitCubeWeight p x * (f x)^2 =
      ∑ S, normalizedBitCoefficient p f S *
        (bitCubeWeight p x * f x * normalizedBitMonomial p S x) := by
    calc
      _ = (bitCubeWeight p x * f x) * f x := by ring
      _ = _ := by
        conv_lhs => arg 2; rw [normalized_bit_cube_expansion p hp hp' f x]
        rw [mul_sum]
        exact sum_congr rfl fun S _ => by ring
  simp_rw [hpoint]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum, ← normalizedBitCoefficient, sq]

/-- The output of one homogeneous bit level after transferring its
orthonormal coefficients from the second marginal to the first. -/
noncomputable def bitLevelTransfer {n : ℕ} (a b : ℝ) (j : ℕ) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) : ℝ :=
  ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => S.card = j),
    normalizedBitCoefficient b f S * normalizedBitMonomial a S x

private theorem transfer_coefficients {n : ℕ} (a b : ℝ) (ha : 0 < a) (ha' : a < 1)
    (j : ℕ) (f : (Fin n → Bool) → ℝ) (T : Finset (Fin n)) :
    normalizedBitCoefficient a (bitLevelTransfer a b j f) T =
      if T.card = j then normalizedBitCoefficient b f T else 0 := by
  classical
  let K := (univ : Finset (Finset (Fin n))).filter (fun S => S.card = j)
  unfold normalizedBitCoefficient
  have he (x : Fin n → Bool) :
      bitCubeWeight a x * bitLevelTransfer a b j f x * normalizedBitMonomial a T x =
        ∑ S ∈ K, normalizedBitCoefficient b f S *
          (bitCubeWeight a x * normalizedBitMonomial a S x * normalizedBitMonomial a T x) := by
    unfold bitLevelTransfer
    simp only [K,mul_sum,sum_mul]
    exact sum_congr rfl fun S _ => by ring
  simp_rw [he]
  rw [sum_comm]
  simp_rw [← mul_sum, normalized_bit_monomial_orthogonal a ha ha', mul_ite,mul_one,mul_zero]
  simp [K,eq_comm,normalizedBitCoefficient]

/-- A transferred level has squared norm at most the source's total
squared norm. -/
theorem bit_level_transfer_square_le {n : ℕ} (a b : ℝ)
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (j : ℕ) (f : (Fin n → Bool) → ℝ) :
    (∑ x, bitCubeWeight a x * (bitLevelTransfer a b j f x)^2) ≤
      ∑ y, bitCubeWeight b y * (f y)^2 := by
  classical
  rw [bit_cube_parseval a ha ha',bit_cube_parseval b hb hb']
  simp_rw [transfer_coefficients a b ha ha']
  exact sum_le_sum fun S _ => by split_ifs <;> simp [sq_nonneg]

private theorem bit_cube_refresh_normalized {n : ℕ} (p η : ℝ)
    (S : Finset (Fin n)) (x : Fin n → Bool) :
    (∑ y, bitCubeRefresh p η x y * normalizedBitMonomial p S y) =
      η^S.card * normalizedBitMonomial p S x := by
  unfold normalizedBitMonomial
  simp_rw [← mul_div_assoc]
  rw [← sum_div, bit_cube_refresh_monomial, mul_div_assoc]

theorem bit_level_transfer_refresh {n : ℕ} (a b η : ℝ) (j : ℕ)
    (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    (∑ y, bitCubeRefresh a η x y * bitLevelTransfer a b j f y) =
      η^j * bitLevelTransfer a b j f x := by
  classical
  let K := (univ : Finset (Finset (Fin n))).filter (fun S => S.card = j)
  have he (y : Fin n → Bool) :
      bitCubeRefresh a η x y * bitLevelTransfer a b j f y =
        ∑ S ∈ K, normalizedBitCoefficient b f S *
          (bitCubeRefresh a η x y * normalizedBitMonomial a S y) := by
    unfold bitLevelTransfer
    simp only [K,mul_sum]
    exact sum_congr rfl fun S _ => by ring
  simp_rw [he]
  rw [sum_comm]
  simp_rw [← mul_sum, bit_cube_refresh_normalized]
  unfold bitLevelTransfer
  rw [mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [(mem_filter.mp hS).2]
  ring

/-- The (L^{256/127}) bound for one level of the marginal transfer. -/
theorem bit_level_transfer_gain {n : ℕ} (a b : ℝ)
    (ha : 1/16 ≤ a) (ha' : a ≤ 15/16) (hb : 0 < b) (hb' : b < 1)
    (j : ℕ) (f : (Fin n → Bool) → ℝ) :
    weightedPNorm (bitCubeWeight a) (256/127) (bitLevelTransfer a b j f) ≤
      Real.sqrt (∑ y, bitCubeWeight b y * (f y)^2) /
        ((1/20 : ℝ)^j)^(1/64 : ℝ) :=
  (bit_cube_homogeneous_gain a ha ha' n j _ (bit_level_transfer_refresh a b (1/20) j f)).trans
    (div_le_div_of_nonneg_right
      (Real.sqrt_le_sqrt (bit_level_transfer_square_le a b (by linarith) (by linarith) hb hb' j f))
      (by positivity))

end WindowSlices
