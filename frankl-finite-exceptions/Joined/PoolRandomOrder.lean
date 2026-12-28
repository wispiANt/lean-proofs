module

public import Joined.Last.Avg
public import Joined.PoolFixedCuts

@[expose] public section

open Finset LastTools
open scoped BigOperators Pointwise

namespace WindowCompare

def rowMembership {M : ℕ} (X : Finset (Fin M)) : Fin M → Bool := fun i => decide (i ∈ X)

def membershipEquiv (M : ℕ) : (Fin M → Bool) ≃ Finset (Fin M) where
  toFun := membershipRow
  invFun := rowMembership
  left_inv x := by
    ext j
    simp [rowMembership, membershipRow]
  right_inv X := by
    ext j
    simp [rowMembership, membershipRow]

def permutePattern {M : ℕ} (σ : Equiv.Perm (Fin M)) (Ω : Type*) :
    (Fin M → Ω) ≃ (Fin M → Ω) where
  toFun h := h ∘ σ.symm
  invFun h := h ∘ σ
  left_inv h := by ext j; simp
  right_inv h := by ext j; simp

theorem permutePattern_count {M : ℕ} (σ : Equiv.Perm (Fin M)) (h : Fin M → Bool) :
    membershipCount (permutePattern σ Bool h) = membershipCount h := by
  exact Equiv.sum_comp σ.symm (fun j => if h j then (1 : ℕ) else 0)

theorem permutePattern_row {M : ℕ} (σ : Equiv.Perm (Fin M)) (h : Fin M → Bool) :
    membershipRow (permutePattern σ Bool h) = σ • membershipRow h := by
  ext j
  rw [Last.mem_smul_iff]
  simp only [membershipRow, mem_filter, mem_univ, true_and]
  rfl

theorem pool_permutation_orbit {M k : ℕ} (x : Fin M → Bool) (hx : membershipCount x = k)
    (f : Finset (Fin M) → ℝ) :
    Last.avg M 0 (fun σ => f (membershipRow (permutePattern σ Bool x))) =
      smean (univ : Finset (Fin M)) k f := by
  simp only [permutePattern_row]
  have hzero : Last.inside M 0 = ∅ := by ext x; simp
  have hslice : Last.slice M 0 k 0 = (univ : Finset (Fin M)).powersetCard k := by
    ext Y
    simp [Last.mem_slice, hzero, mem_powersetCard]
  have hX : membershipRow x ∈ Last.slice M 0 k 0 := by
    simp [Last.mem_slice, hzero, membership_row_card, hx]
  simpa only [hslice, smean] using Last.avg_slice hX f

noncomputable def poolOrderLaw {M : ℕ} (p : (Fin M → Bool) → ℝ)
    (σ : Equiv.Perm (Fin M)) (x : Fin M → Bool) : ℝ :=
  p ((permutePattern σ Bool).symm x)

theorem pool_order_law {M : ℕ} (p : (Fin M → Bool) → ℝ) (hp : Window.IsFiniteLaw univ p)
    (σ : Equiv.Perm (Fin M)) : Window.IsFiniteLaw univ (poolOrderLaw p σ) := by
  refine ⟨fun x _ => hp.1 _ (mem_univ _), ?_⟩
  simp only [poolOrderLaw]
  rw [Equiv.sum_comp]
  exact hp.2

theorem pool_order_rank {M k : ℕ} (p : (Fin M → Bool) → ℝ)
    (hRank : ∀ x, p x ≠ 0 → membershipCount x = k)
    (σ : Equiv.Perm (Fin M)) (x : Fin M → Bool) (hx : poolOrderLaw p σ x ≠ 0) :
    membershipCount x = k := by
  have h := hRank _ hx
  have he : (permutePattern σ Bool).symm = permutePattern σ.symm Bool := rfl
  rwa [he, permutePattern_count] at h

noncomputable def poolUniformPattern (M k : ℕ) (x : Fin M → Bool) : ℝ :=
  if membershipCount x = k then ((M.choose k : ℝ)⁻¹) else 0

theorem pool_order_entropy {M k : ℕ} (p : (Fin M → Bool) → ℝ) (σ : Equiv.Perm (Fin M)) :
    relativeEntropy univ (poolOrderLaw p σ) (poolUniformPattern M k) =
      relativeEntropy univ p (poolUniformPattern M k) := by
  unfold relativeEntropy
  rw [← Equiv.sum_comp (permutePattern σ Bool)]
  simp [poolOrderLaw, poolUniformPattern, permutePattern_count]

theorem pool_random_order_marginal {M k : ℕ} (p : (Fin M → Bool) → ℝ)
    (hp : Window.IsFiniteLaw univ p) (hRank : ∀ x, p x ≠ 0 → membershipCount x = k)
    (f : Finset (Fin M) → ℝ) :
    Last.avg M 0 (fun σ => ∑ x, poolOrderLaw p σ x * f (membershipRow x)) =
      smean univ k f := by
  calc
    _ = Last.avg M 0 (fun σ => ∑ x, p x * f (membershipRow (permutePattern σ Bool x))) := by
      congr 1
      funext σ
      rw [← Equiv.sum_comp (permutePattern σ Bool)]
      simp [poolOrderLaw]
    _ = ∑ x, p x * Last.avg M 0 (fun σ => f (membershipRow (permutePattern σ Bool x))) := by
      rw [Last.avg_sum]
      exact sum_congr rfl fun x _ => Last.avg_mul _ _
    _ = smean univ k f := by
      rw [← one_mul (smean univ k f), ← hp.2, sum_mul]
      apply sum_congr rfl
      intro x _
      by_cases hx : p x = 0
      · simp [hx]
      · rw [pool_permutation_orbit x (hRank x hx)]

theorem pool_uniform_pattern_average {M k : ℕ} (f : Finset (Fin M) → ℝ) :
    (∑ x : Fin M → Bool, poolUniformPattern M k x * f (membershipRow x)) = smean univ k f := by
  rw [← Equiv.sum_comp (membershipEquiv M).symm, smean_eq, card_univ, Fintype.card_fin]
  have he (x : Finset (Fin M)) : membershipRow ((membershipEquiv M).symm x) = x :=
    (membershipEquiv M).apply_symm_apply x
  simp only [poolUniformPattern, ← membership_row_card, he, ite_mul, zero_mul, ← sum_filter]
  rw [← mul_sum, div_eq_inv_mul]
  have hslice : (univ : Finset (Finset (Fin M))).filter (fun X => X.card = k) =
      (univ : Finset (Fin M)).powersetCard k := by
    ext X
    simp [mem_powersetCard]
  rw [hslice]


end WindowCompare
