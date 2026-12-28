module

public import Joined.WindowMerge.MergeCoefficientVariance

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- Exact conditional expansion of the second moment of the cubic
coefficient at a fixed number of triples. The mean is centered
at the Poisson rate, so the third contribution is the count bias. -/
theorem conditional_cubic_coefficient_second_moment {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (n : ℕ) (H : Fin n → Ω → ℝ) (κ l m V C : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x = 1)
    (hmean : ∀ i, ∑ x, w x*H i x = m)
    (hvar : ∀ i, ∑ x, w x*(H i x-m)^2 ≤ V)
    (hcov : ∀ i j, i ≠ j → ∑ x, w x*(H i x-m)*(H j x-m) ≤ C) :
    (∑ x, w x*(κ*(∑ i, H i x)-κ*l*m)^2) ≤
      κ^2*((n:ℝ)*V+(n:ℝ)*((n:ℝ)-1)*C+((n:ℝ)-l)^2*m^2) := by
  classical
  let Z (i : Fin n) (x : Ω) := H i x-m
  let q := ((n:ℝ)-l)*m
  have hz (i : Fin n) : ∑ x, w x*Z i x = 0 := by
    simp only [Z,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hmean,hn,one_mul,sub_self]
  have hExpand (x : Ω) :
      w x*(κ*(∑ i, H i x)-κ*l*m)^2 =
        κ^2*((∑ i, ∑ j, w x*Z i x*Z j x)+2*q*(∑ i, w x*Z i x)+w x*q^2) := by
    have hsum : (∑ i, H i x) = (∑ i, Z i x)+(n:ℝ)*m := by
      simp [Z,Finset.sum_sub_distrib]
    rw [hsum]
    simp only [← Finset.mul_sum,← Finset.sum_mul]
    dsimp only [q]
    ring
  simp_rw [hExpand]
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib]
  have hclosed : (∑ x, 2*q*(∑ i, w x*Z i x)) = (2*q)*(∑ i, ∑ x, w x*Z i x) := by
    calc
      _ = (2*q)*(∑ x, ∑ i, w x*Z i x) := (Finset.mul_sum _ _ _).symm
      _ = _ := congrArg (fun r => (2*q)*r) Finset.sum_comm
  have hsum : (∑ x, ∑ i, ∑ j, w x*Z i x*Z j x) =
      ∑ i, ∑ j, ∑ x, w x*Z i x*Z j x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hclosed,hsum,← Finset.sum_mul,hn]
  simp only [hz,Finset.sum_const_zero,mul_zero,add_zero,one_mul]
  have hdiag (i : Fin n) : ∑ j, ∑ x, w x*Z i x*Z j x ≤ V+((n:ℝ)-1)*C := by
    have hpart := Finset.sum_erase_add Finset.univ (fun j : Fin n => ∑ x, w x*Z i x*Z j x) (Finset.mem_univ i)
    rw [← hpart]
    have hD : (∑ x, w x*Z i x*Z i x) ≤ V := by
      simpa only [Z,mul_assoc,← pow_two] using hvar i
    have hC' : (∑ j ∈ Finset.univ.erase i, ∑ x, w x*Z i x*Z j x) ≤
        ∑ _ ∈ Finset.univ.erase i, C := by
      apply Finset.sum_le_sum
      intro j hj
      exact hcov _ _ (Ne.symm (Finset.mem_erase.mp hj).1)
    refine (add_le_add hC' hD).trans_eq ?_
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin]
    have hn' : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt)
    rw [Nat.cast_sub hn']
    push_cast
    ring
  have h := (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ => hdiag i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  refine mul_le_mul_of_nonneg_left ((add_le_add_left h _).trans_eq ?_) (sq_nonneg _)
  dsimp only [q]
  ring

end
end WindowMerge
