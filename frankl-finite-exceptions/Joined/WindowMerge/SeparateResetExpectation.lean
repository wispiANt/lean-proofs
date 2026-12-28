module

public import Joined.WindowMerge.JointResetExpectation

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

private theorem degree_product_separate {Ω : Type*}
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (f g : ℕ → Ω → ℝ) (n m M : ℕ) (hn : n ≤ M) (hm : m ≤ M)
    (h : ℕ → ℕ → ℝ)
    (hex : ∀ A ⊆ Finset.range n, ∀ B ⊆ Finset.range m,
      E ((∏ i ∈ A, f i)*(∏ i ∈ B, g i)) = h A.card B.card) :
    E ((∏ i ∈ Finset.range n, (1+f i))*(∏ i ∈ Finset.range m, (1+g i))) =
      ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1), (n.choose j:ℝ)*(m.choose k:ℝ)*h j k := by
  have inner (A : Finset ℕ) (hA : A ⊆ Finset.range n) :
      (∑ B ∈ (Finset.range m).powerset, E ((∏ i ∈ A, f i)*(∏ i ∈ B, g i))) =
        ∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*h A.card k := by
    rw [Finset.powerset_card_biUnion,
      Finset.sum_biUnion ((Finset.range m).pairwise_disjoint_powersetCard.set_pairwise _),
      Finset.card_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    have he (B : Finset ℕ) (hB : B ∈ (Finset.range m).powersetCard k) :
        E ((∏ i ∈ A, f i)*(∏ i ∈ B, g i)) = h A.card k := by
      obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.1 hB
      rw [hex A hA B hsub,hcard]
    rw [Finset.sum_congr rfl he,Finset.sum_const,Finset.card_powersetCard,nsmul_eq_mul,
      Finset.card_range]
  have hb (j : ℕ) :
      (∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*h j k) =
        ∑ k ∈ Finset.range (M+1), (m.choose k:ℝ)*h j k := by
    apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
    intro k _ hk
    rw [Nat.choose_eq_zero_of_lt (by simpa using hk),Nat.cast_zero,zero_mul]
  rw [Finset.prod_one_add,Finset.prod_one_add,Finset.sum_mul,map_sum,
    Finset.powerset_card_biUnion,
    Finset.sum_biUnion ((Finset.range n).pairwise_disjoint_powersetCard.set_pairwise _),
    Finset.card_range]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (show n+1 ≤ M+1 by omega))]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have he (A : Finset ℕ) (hA : A ∈ (Finset.range n).powersetCard j) :
        E ((∏ i ∈ A, f i)*∑ B ∈ (Finset.range m).powerset, ∏ i ∈ B, g i) =
          ∑ k ∈ Finset.range (M+1), (m.choose k:ℝ)*h j k := by
      obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.1 hA
      rw [Finset.mul_sum,map_sum,inner A hsub,hcard,hb]
    rw [Finset.sum_congr rfl he,Finset.sum_const,Finset.card_powersetCard,nsmul_eq_mul,
      Finset.card_range,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · intro j _ hj
    simp only [Nat.choose_eq_zero_of_lt (show n < j by simpa using hj),
      Nat.cast_zero,zero_mul,Finset.sum_const_zero]

/-- Expanding the product under two independent reset counts yields
the product of their individual degree survival factors. -/
theorem separate_reset_slot_expectation {Ω : Type*}
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (f g : ℕ → Ω → ℝ) (M : ℕ)
    (l₁ l₂ t u : ℝ) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hM₁ : ⌊l₁+l₁⌋₊ ≤ M) (hM₂ : ⌊l₂+l₂⌋₊ ≤ M) (h : ℕ → ℕ → ℝ)
    (hex : ∀ A ⊆ Finset.range ⌊l₁+l₁⌋₊, ∀ B ⊆ Finset.range ⌊l₂+l₂⌋₊,
      E ((∏ i ∈ A, f i)*(∏ i ∈ B, g i)) = h A.card B.card) :
    (∑ n : Fin (⌊l₁+l₁⌋₊+1), ∑ m : Fin (⌊l₂+l₂⌋₊+1),
      (resetCountMass l₁ n * resetCountMass l₂ m) *
      E ((∏ i ∈ Finset.range n.val, (1+(t/l₁) • f i))*
        (∏ i ∈ Finset.range m.val, (1+(u/l₂) • g i)))) =
      ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
        (t^j/(j.factorial:ℝ))*(u^k/(k.factorial:ℝ))*h j k*
        (resetPoissonCoefficient l₁ j*resetPoissonCoefficient l₂ k) := by
  let c := t/l₁
  let d := u/l₂
  let H (j k : ℕ) := c^j*d^k*h j k
  have hf (A : Finset ℕ) :
      (∏ i ∈ A, c • f i) = (c^A.card) • (∏ i ∈ A, f i) := by
    ext x
    simp only [Finset.prod_apply,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const]
  have hg (B : Finset ℕ) :
      (∏ i ∈ B, d • g i) = (d^B.card) • (∏ i ∈ B, g i) := by
    ext x
    simp only [Finset.prod_apply,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const]
  have he (n : Fin (⌊l₁+l₁⌋₊+1)) (m : Fin (⌊l₂+l₂⌋₊+1)) :
      E ((∏ i ∈ Finset.range n.val, (1+c • f i))*(∏ i ∈ Finset.range m.val, (1+d • g i))) =
        ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
          (n.val.choose j:ℝ)*(m.val.choose k:ℝ)*H j k := by
    apply degree_product_separate _ _ _ _ _ _ ((Nat.le_of_lt_succ n.isLt).trans hM₁)
      ((Nat.le_of_lt_succ m.isLt).trans hM₂)
    intro A ha B hb
    rw [hf,hg,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      hex A (ha.trans (Finset.range_subset_range.2 (Nat.le_of_lt_succ n.isLt)))
        B (hb.trans (Finset.range_subset_range.2 (Nat.le_of_lt_succ m.isLt)))]
    dsimp only [H]
    ring
  change (∑ n : Fin (⌊l₁+l₁⌋₊+1), ∑ m : Fin (⌊l₂+l₂⌋₊+1),
      (resetCountMass l₁ n * resetCountMass l₂ m) *
      E ((∏ i ∈ Finset.range n.val, (1+c • f i))*(∏ i ∈ Finset.range m.val, (1+d • g i)))) = _
  simp only [he,Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (M+1))]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hf₁ (n : Fin (⌊l₁+l₁⌋₊+1)) (m : Fin (⌊l₂+l₂⌋₊+1)) :
      resetCountMass l₁ n * resetCountMass l₂ m *
        ((n.val.choose j:ℝ)*(m.val.choose k:ℝ)*H j k) =
      ((resetCountMass l₁ n*((n.val.choose j:ℝ)*c^j)) *
        (resetCountMass l₂ m*((m.val.choose k:ℝ)*d^k)))*h j k := by dsimp only [H]; ring
  simp only [hf₁,← Finset.sum_mul,← Finset.mul_sum]
  have hc₁ := joint_reset_poisson_coefficient_exact l₁ t 0 hl₁ j 0
  have hc₂ := joint_reset_poisson_coefficient_exact l₂ u 0 hl₂ k 0
  simp only [Nat.choose_zero_right,Nat.factorial_zero,Nat.cast_one,add_zero,pow_zero,div_one,mul_one] at hc₁ hc₂
  rw [hc₁,hc₂]
  ring

/-- Bounded test expectations under a shared reset count and two
separate reset counts differ by the sum of three truncation tails
when the marked-position coefficient table agrees. -/
theorem joint_reset_experiments_compare_signed {Ω Ξ : Type*}
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (E' : (Ξ → ℝ) →ₗ[ℝ] ℝ)
    (f g : ℕ → Ω → ℝ) (f' g' : ℕ → Ξ → ℝ) (M : ℕ)
    (l l₁ l₂ t u : ℝ) (hl : 0 < l) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hclip : |t| + |u| ≤ l/18)
    (hclip₁ : |t| + |u| ≤ l₁/18) (hclip₂ : |t| + |u| ≤ l₂/18)
    (hM : ⌊l+l⌋₊ ≤ M) (hM₁ : ⌊l₁+l₁⌋₊ ≤ M) (hM₂ : ⌊l₂+l₂⌋₊ ≤ M)
    (h : ℕ → ℕ → ℝ) (hh : ∀ j k, |h j k| ≤ 1)
    (hex : ∀ n ≤ ⌊l+l⌋₊, ∀ A ⊆ Finset.range n, ∀ B ⊆ (Finset.range n) \ A,
      E ((∏ i ∈ A, f i)*(∏ i ∈ B, g i)) = h A.card B.card)
    (hex' : ∀ A ⊆ Finset.range ⌊l₁+l₁⌋₊, ∀ B ⊆ Finset.range ⌊l₂+l₂⌋₊,
      E' ((∏ i ∈ A, f' i)*(∏ i ∈ B, g' i)) = h A.card B.card) :
    |(∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n *
      E (∏ i ∈ Finset.range n.val, (1+(t/l) • f i+(u/l) • g i))) -
     (∑ n : Fin (⌊l₁+l₁⌋₊+1), ∑ m : Fin (⌊l₂+l₂⌋₊+1),
      (resetCountMass l₁ n * resetCountMass l₂ m) *
      E' ((∏ i ∈ Finset.range n.val, (1+(t/l₁) • f' i))*
        (∏ i ∈ Finset.range m.val, (1+(u/l₂) • g' i))))| ≤
      Real.exp (-l/12)+Real.exp (-l₁/12)+Real.exp (-l₂/12) := by
  rw [joint_reset_slot_expectation E f g M l t u hl hM h hex,
    separate_reset_slot_expectation E' f' g' M l₁ l₂ t u hl₁ hl₂ hM₁ hM₂ h hex']
  simp only [← Finset.sum_sub_distrib,← mul_sub]
  exact joint_poisson_cutoff_compare_signed l l₁ l₂ t u hclip hclip₁ hclip₂ (M+1) (M+1) h hh

theorem joint_reset_experiments_compare {Ω Ξ : Type*}
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (E' : (Ξ → ℝ) →ₗ[ℝ] ℝ)
    (f g : ℕ → Ω → ℝ) (f' g' : ℕ → Ξ → ℝ) (M : ℕ)
    (l l₁ l₂ t u : ℝ) (hl : 0 < l) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hclip : t+u ≤ l/18)
    (hclip₁ : t+u ≤ l₁/18) (hclip₂ : t+u ≤ l₂/18)
    (hM : ⌊l+l⌋₊ ≤ M) (hM₁ : ⌊l₁+l₁⌋₊ ≤ M) (hM₂ : ⌊l₂+l₂⌋₊ ≤ M)
    (h : ℕ → ℕ → ℝ) (hh : ∀ j k, |h j k| ≤ 1)
    (hex : ∀ n ≤ ⌊l+l⌋₊, ∀ A ⊆ Finset.range n, ∀ B ⊆ (Finset.range n) \ A,
      E ((∏ i ∈ A, f i)*(∏ i ∈ B, g i)) = h A.card B.card)
    (hex' : ∀ A ⊆ Finset.range ⌊l₁+l₁⌋₊, ∀ B ⊆ Finset.range ⌊l₂+l₂⌋₊,
      E' ((∏ i ∈ A, f' i)*(∏ i ∈ B, g' i)) = h A.card B.card) :
    |(∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n *
      E (∏ i ∈ Finset.range n.val, (1+(t/l) • f i+(u/l) • g i))) -
     (∑ n : Fin (⌊l₁+l₁⌋₊+1), ∑ m : Fin (⌊l₂+l₂⌋₊+1),
      (resetCountMass l₁ n * resetCountMass l₂ m) *
      E' ((∏ i ∈ Finset.range n.val, (1+(t/l₁) • f' i))*
        (∏ i ∈ Finset.range m.val, (1+(u/l₂) • g' i))))| ≤
      Real.exp (-l/12)+Real.exp (-l₁/12)+Real.exp (-l₂/12) := by
  rw [← abs_of_nonneg ht, ← abs_of_nonneg hu] at hclip hclip₁ hclip₂
  exact joint_reset_experiments_compare_signed E E' f g f' g' M l l₁ l₂ t u
    hl hl₁ hl₂ hclip hclip₁ hclip₂ hM hM₁ hM₂ h hh hex hex'


end
end WindowMerge
