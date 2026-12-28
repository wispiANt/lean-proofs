module

public import Joined.Location.PrecisionCoefficients

@[expose] public section

namespace Window.Location

open Finset

/-- Orthogonal part centering: subtracting the part mean minimizes
the square error against a constant on that part. -/
theorem part_variance_decomposition {n : ℕ} (I : Row n) (v : Fin n → ℝ) (c : ℝ) :
    (∑ x ∈ I, (v x-c)^2) =
      (∑ x ∈ I, (v x-partMean I v)^2) + (I.card:ℝ)*(partMean I v-c)^2 := by
  let a := partMean I v
  have ha : (∑ x ∈ I, (v x-a)) = 0 := by
    rw [sum_sub_distrib,show (∑ _ ∈ I, a) = ∑ x ∈ I, v x from sum_partMean I v,sub_self]
  calc
    _ = ∑ x ∈ I, ((v x-a)^2+2*(v x-a)*(a-c)+(a-c)^2) := by
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum,← sum_mul,ha,zero_mul,a,
        mul_zero,add_zero,sum_const,nsmul_eq_mul]

/-- The difference of the two part means is the whole projection onto
the centered prefix indicator. -/
theorem part_mean_gap_energy {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    (v : Fin n → ℝ) (hv : ∑ x, v x = 0) :
    let I := initialSegment n m
    let J := Iᶜ
    let u := partMean I v
    let w := partMean J v
    (∑ x : Fin n, v x^2) =
      (∑ x ∈ I, (v x-u)^2) + (∑ x ∈ J, (v x-w)^2) +
        ((m:ℝ)*(1-(m:ℝ)/n))*(w-u)^2 := by
  intro I J u w
  have hIc : (I.card:ℝ) = m := by dsimp [I]; rw [card_initialSegment hmn.le]
  have hJc : (J.card:ℝ) = (n:ℝ)-m := by
    dsimp [J,I]
    rw [card_compl,Fintype.card_fin,card_initialSegment hmn.le,Nat.cast_sub hmn.le]
  have hI₁ : (∑ x ∈ I, v x) = (m:ℝ)*u := by
    rw [← sum_partMean I v,sum_const,nsmul_eq_mul,hIc]
  have hJ₁ : (∑ x ∈ J, v x) = ((n:ℝ)-m)*w := by
    rw [← sum_partMean J v,sum_const,nsmul_eq_mul,hJc]
  have hsum : (m:ℝ)*u+((n:ℝ)-m)*w = 0 := by
    have he := sum_add_sum_compl I (fun x => v x)
    change (∑ x ∈ I, v x) + (∑ x ∈ J, v x) = _ at he
    rwa [hI₁,hJ₁,hv] at he
  have hN : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hA := part_variance_decomposition I v 0
  have hB := part_variance_decomposition J v 0
  simp only [sub_zero,hIc,hJc] at hA hB
  have hEnergy : (m:ℝ)*u^2+((n:ℝ)-m)*w^2 = ((m:ℝ)*(1-(m:ℝ)/n))*(w-u)^2 := by
    field_simp
    linear_combination ((m:ℝ)*u+((n:ℝ)-m)*w)*hsum
  have he := sum_add_sum_compl I (fun x => (v x)^2)
  change (∑ x ∈ I, v x^2)+(∑ x ∈ J, v x^2) = _ at he
  rw [← he,hA,hB]
  linarith only [hEnergy]

end Window.Location
