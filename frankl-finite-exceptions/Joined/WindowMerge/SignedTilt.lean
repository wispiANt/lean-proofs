module

public import Joined.WindowMerge.PoolSampling

@[expose] public section

namespace WindowMerge

private theorem reverse_pool_score {K : ℕ} {I O α : Type*} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α] (v : α → ℝ)
    (l t : ℝ) (f : Finset α → ℝ) :
    tiltedPoolExpect (K := K) (I := I) (O := O) (-v) l (-t) f =
      tiltedPoolExpect (K := K) (I := I) (O := O) v l t f := by
  have he (j : ℕ) : ((-t)/l) • (poolSlot (K := K) (I := I) (O := O) (-v) j) =
      (t/l) • (poolSlot v j) := by
    funext e
    simp only [Pi.smul_apply,smul_eq_mul,poolSlot,Pi.neg_apply]
    split <;> ring
  simp only [tiltedPoolExpect,he]

theorem tilted_pool_compare_signed {K : ℕ} {I O α : Type*} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α] (v : α → ℝ)
    (l₁ l₂ t : ℝ) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (h₁ : |t| ≤ l₁/18) (h₂ : |t| ≤ l₂/18) (hK₁ : ⌊l₁+l₁⌋₊ < K) (hK₂ : ⌊l₂+l₂⌋₊ < K)
    (f : Finset α → ℝ) (hf : ∀ u, |f u| ≤ 1) (hv : ∀ i j, |v i - v j| ≤ 1) :
    |tiltedPoolExpect (K := K) (I := I) (O := O) v l₁ t f -
      tiltedPoolExpect (K := K) (I := I) (O := O) v l₂ t f| ≤
      Real.exp (-l₁/12) + Real.exp (-l₂/12) := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht] at h₁ h₂
    exact tilted_pool_compare v l₁ l₂ t hl₁ hl₂ ht h₁ h₂ hK₁ hK₂ f hf hv
  rw [abs_of_nonpos ht] at h₁ h₂
  rw [← reverse_pool_score v l₁ t,← reverse_pool_score v l₂ t]
  apply tilted_pool_compare _ _ _ _ hl₁ hl₂ (neg_nonneg.mpr ht) h₁ h₂ hK₁ hK₂ _ hf
  intro i j
  simp only [Pi.neg_apply,neg_sub_neg]
  exact hv j i

end WindowMerge
