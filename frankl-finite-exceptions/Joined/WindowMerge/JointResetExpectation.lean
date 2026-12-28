module

public import Joined.WindowMerge.JointResetCoefficient

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

private theorem sum_range_add_zeros {R : Type*} [AddCommMonoid R]
    (f : ℕ → R) {n m : ℕ} (h : n ≤ m) (hz : ∀ i, n ≤ i → f i = 0) :
    (∑ i ∈ Finset.range n, f i) = ∑ i ∈ Finset.range m, f i :=
  Finset.sum_subset (Finset.range_subset_range.mpr h) fun i _ hi =>
    hz i (Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h)))

/-- Put the two-degree expansion on a fixed rectangle before
averaging the random shared count. -/
theorem joint_slot_expectation_rectangular {Ω : Type*}
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (f g : ℕ → Ω → ℝ) (n M : ℕ) (hn : n ≤ M)
    (h : ℕ → ℕ → ℝ)
    (hex : ∀ A ⊆ Finset.range n, ∀ B ⊆ (Finset.range n) \ A,
      E ((∏ i ∈ A, f i)*(∏ i ∈ B, g i)) = h A.card B.card) :
    E (∏ i ∈ Finset.range n, (1+f i+g i)) =
      ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
        (n.choose j:ℝ)*((n-j).choose k:ℝ)*h j k := by
  rw [joint_slot_product_expectation E f g n h hex]
  have hk (j : ℕ) : (∑ k ∈ Finset.range (n-j+1), ((n-j).choose k:ℝ)*h j k) =
      ∑ k ∈ Finset.range (M+1), ((n-j).choose k:ℝ)*h j k := by
    apply sum_range_add_zeros _ (by omega)
    intro k hk
    rw [Nat.choose_eq_zero_of_lt (by omega : n-j < k),Nat.cast_zero,zero_mul]
  simp_rw [hk,Finset.mul_sum,mul_assoc]
  apply sum_range_add_zeros _ (by omega)
  intro j hj
  simp only [Nat.choose_eq_zero_of_lt (by omega : n < j),Nat.cast_zero,zero_mul,Finset.sum_const_zero]

/-- With a shared reset count, exchangeability at each fixed count
gives precisely the two-variable Poisson expansion used in the
split-law comparison. -/
theorem joint_reset_slot_expectation {Ω : Type*}
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (f g : ℕ → Ω → ℝ) (M : ℕ)
    (l t u : ℝ) (hl : 0 < l) (hM : ⌊l+l⌋₊ ≤ M) (h : ℕ → ℕ → ℝ)
    (hex : ∀ n ≤ ⌊l+l⌋₊, ∀ A ⊆ Finset.range n, ∀ B ⊆ (Finset.range n) \ A,
      E ((∏ i ∈ A, f i)*(∏ i ∈ B, g i)) = h A.card B.card) :
    (∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n *
      E (∏ i ∈ Finset.range n.val, (1+(t/l) • f i+(u/l) • g i))) =
      ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
        (t^j/(j.factorial:ℝ))*(u^k/(k.factorial:ℝ))*h j k*resetPoissonCoefficient l (j+k) := by
  let c := t/l
  let d := u/l
  have hf (A : Finset ℕ) :
      (∏ i ∈ A, c • f i) = (c^A.card) • (∏ i ∈ A, f i) := by
    ext x
    simp only [Finset.prod_apply,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const]
  have hg (B : Finset ℕ) :
      (∏ i ∈ B, d • g i) = (d^B.card) • (∏ i ∈ B, g i) := by
    ext x
    simp only [Finset.prod_apply,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const]
  let H (j k : ℕ) := c^j*d^k*h j k
  have he (n : Fin (⌊l+l⌋₊+1)) :
      E (∏ i ∈ Finset.range n.val, (1+c • f i+d • g i)) =
        ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
          (n.val.choose j:ℝ)*((n.val-j).choose k:ℝ)*H j k := by
    apply joint_slot_expectation_rectangular _ _ _ _ _ ((Nat.le_of_lt_succ n.isLt).trans hM)
    intro A ha B hb
    rw [hf,hg,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      hex n (Nat.le_of_lt_succ n.isLt) A ha B hb]
    dsimp only [H]
    ring
  change (∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n *
      E (∏ i ∈ Finset.range n.val, (1+c • f i+d • g i))) = _
  simp only [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [H]
  have hh (n : Fin (⌊l+l⌋₊+1)) :
      resetCountMass l n*((n.val.choose j:ℝ)*((n.val-j).choose k:ℝ) * (c^j*d^k*h j k)) =
      (resetCountMass l n*((n.val.choose j:ℝ)*((n.val-j).choose k:ℝ)*c^j*d^k))*h j k := by ring
  simp only [hh,← Finset.sum_mul]
  rw [joint_reset_poisson_coefficient_exact l t u hl j k]
  ring

end
end WindowMerge
