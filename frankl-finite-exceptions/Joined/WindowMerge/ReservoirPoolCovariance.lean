module

public import Joined.WindowMerge.ReservoirCovariance
public import Joined.WindowMerge.ReservoirPools

@[expose] public section

open scoped BigOperators

set_option synthInstance.maxSize 256

namespace WindowMerge

noncomputable section

attribute [local instance 10000] IsStrictOrderedRing.toCharZero

variable {K₁ K₂ : ℕ} {I₁ I₂ O₁ O₂ Z Λ : Type*}
variable [Fintype I₁] [Fintype I₂] [Fintype O₁] [Fintype O₂] [Fintype Z] [Fintype Λ]
variable [DecidableEq I₁] [DecidableEq I₂] [DecidableEq O₁] [DecidableEq O₂]
variable [DecidableEq Z] [DecidableEq Λ]

/-- The reference order for two separate reset-count pools in disjoint reservoirs. -/
abbrev SeparatePoolOrder (K₁ K₂ : ℕ) (I₁ I₂ O₁ O₂ Z Λ : Type*) :=
  (PoolPositions K₁ I₁ O₁ ⊕ (PoolPositions K₂ I₂ O₂ ⊕ Z)) ≃ Λ


/-- All three test expectations are taken using the same separate-pool law.
The joint test uses both children and the two marginals replace one test by one. -/
def separatePoolTest (v : Λ → ℝ) (l₁ l₂ t u : ℝ) (F G : Finset Λ → ℝ)
    [Nonempty (SeparatePoolOrder K₁ K₂ I₁ I₂ O₁ O₂ Z Λ)] : ℝ :=
  𝔼 e : SeparatePoolOrder K₁ K₂ I₁ I₂ O₁ O₂ Z Λ,
    orderedResetPoolTest v l₁ t F (e ∘ Sum.inl) *
      orderedResetPoolTest v l₂ u G (e ∘ Sum.inr ∘ Sum.inl)

set_option maxHeartbeats 1000000 in
/-- The enlarged-pool spectral bound for independent reset counts and signed tilts. -/
theorem separate_pool_covariance
    [Nonempty (SeparatePoolOrder K₁ K₂ I₁ I₂ O₁ O₂ Z Λ)]
    (v : Λ → ℝ) (l₁ l₂ t u : ℝ) (F G : Finset Λ → ℝ)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (ht : |t| ≤ l₁) (hu : |u| ≤ l₂)
    (hK₁ : ⌊l₁+l₁⌋₊ ≤ K₁) (hK₂ : ⌊l₂+l₂⌋₊ ≤ K₂)
    (ha : Fintype.card (PoolPositions K₁ I₁ O₁) < Fintype.card Λ)
    (hb : Fintype.card (PoolPositions K₂ I₂ O₂) < Fintype.card Λ)
    (hF : ∀ T, F T ∈ Set.Icc (0:ℝ) 1) (hG : ∀ T, G T ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ i j, |v i-v j| ≤ 1) :
    let P := separatePoolTest (K₁ := K₁) (K₂ := K₂) (I₁ := I₁) (I₂ := I₂)
      (O₁ := O₁) (O₂ := O₂) (Z := Z) v l₁ l₂ t u
    let a := Fintype.card (PoolPositions K₁ I₁ O₁)
    let b := Fintype.card (PoolPositions K₂ I₂ O₂)
    let N := Fintype.card Λ
    let p := P F (fun _ => 1)
    let q := P (fun _ => 1) G
    p ∈ Set.Icc (0:ℝ) 1 ∧ q ∈ Set.Icc (0:ℝ) 1 ∧
      |P F G-p*q| ≤ Real.sqrt (((a:ℝ)/(N-b:ℕ))*((b:ℝ)/(N-a:ℕ)))*
        Real.sqrt (p*(1-p))*Real.sqrt (q*(1-q)) := by
  intro P a b N p q
  let E := SeparatePoolOrder K₁ K₂ I₁ I₂ O₁ O₂ Z Λ
  let L (e : E) := Finset.univ.image (e ∘ Sum.inl)
  let R (e : E) := Finset.univ.image (e ∘ Sum.inr ∘ Sum.inl)
  let f (U : Finset Λ) (F : Finset Λ → ℝ) :=
    orderedReservoirMean U
      (orderedResetPoolTest (K := K₁) (I := I₁) (O := O₁) v l₁ t F)
  let g (U : Finset Λ) (G : Finset Λ → ℝ) :=
    orderedReservoirMean U
      (orderedResetPoolTest (K := K₂) (I := I₂) (O := O₂) v l₂ u G)
  have hf (U : Finset Λ) : f U F ∈ Set.Icc (0:ℝ) 1 :=
    ordered_reset_pool_test_range v l₁ t F U hl₁ ht hK₁ hF hv
  have hg (U : Finset Λ) : g U G ∈ Set.Icc (0:ℝ) 1 :=
    ordered_reset_pool_test_range v l₂ u G U hl₂ hu hK₂ hG hv
  have hL (e : E) : f (L e) (fun _ => 1) = 1 := by
    have : Nonempty (PoolPositions K₁ I₁ O₁ ≃ L e) :=
      ⟨reservoirRangeEquiv _ (e.injective.comp Sum.inl_injective)⟩
    exact ordered_reset_pool_test_one v l₁ t _ hK₁
  have hR (e : E) : g (R e) (fun _ => 1) = 1 := by
    have : Nonempty (PoolPositions K₂ I₂ O₂ ≃ R e) :=
      ⟨reservoirRangeEquiv _ (e.injective.comp (Sum.inr_injective.comp Sum.inl_injective))⟩
    exact ordered_reset_pool_test_one v l₂ u _ hK₂
  have he (F G : Finset Λ → ℝ) : P F G = 𝔼 e : E, f (L e) F*g (R e) G :=
    ordered_reservoir_product _ _
  have hp : p = 𝔼 e : E, f (L e) F := by simp only [p, he, hR, mul_one]
  have hq : q = 𝔼 e : E, g (R e) G := by simp only [q, he, hL, one_mul]
  rw [hp, hq, he]
  refine ⟨⟨Finset.expect_nonneg fun e _ => (hf (L e)).1, ?_⟩,
    ⟨Finset.expect_nonneg fun e _ => (hg (R e)).1, ?_⟩, ?_⟩
  · simpa using (Finset.expect_le_expect (s := Finset.univ) (g := fun _ : E => (1:ℝ)) fun e _ => (hf (L e)).2)
  · simpa using (Finset.expect_le_expect (s := Finset.univ) (g := fun _ : E => (1:ℝ)) fun e _ => (hg (R e)).2)
  · simpa only [Finset.card_univ, N, a, b, L, R, E] using
      (ordered_reservoir_covariance (A := PoolPositions K₁ I₁ O₁)
        (B := PoolPositions K₂ I₂ O₂) (O := Z) (fun U => f U F) (fun U => g U G) ha hb hf hg)

end
end WindowMerge
