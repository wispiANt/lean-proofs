module

public import Joined.WindowMerge.JointOrderedExperiments
public import Joined.WindowMerge.ReservoirPoolCovariance

@[expose] public section

open scoped BigOperators

set_option synthInstance.maxSize 256

namespace WindowMerge

noncomputable section

variable {K₁ K₂ : ℕ} {I₁ I₂ O₁ O₂ Z Λ : Type*}
variable [Fintype I₁] [Fintype I₂] [Fintype O₁] [Fintype O₂] [Fintype Z] [Fintype Λ]
variable [DecidableEq I₁] [DecidableEq I₂] [DecidableEq O₁] [DecidableEq O₂]
variable [DecidableEq Z] [DecidableEq Λ]

abbrev ReservoirMergePositions (K₁ K₂ : ℕ) (I₁ I₂ O₁ O₂ Z : Type*) :=
  JointRowPositions (Fin K₁ ⊕ I₁) (Fin K₂ ⊕ I₂)
    ((Fin K₁ ⊕ O₁) ⊕ ((Fin K₂ ⊕ O₂) ⊕ Z))

/-- Reindex the same positions by enlarged reservoir instead of by selected row. -/
def reservoirMergeReindex :
    ReservoirMergePositions K₁ K₂ I₁ I₂ O₁ O₂ Z ≃
      (PoolPositions K₁ I₁ O₁ ⊕ (PoolPositions K₂ I₂ O₂ ⊕ Z)) where
  toFun
    | .inl a => .inl (.inl a)
    | .inr (.inl b) => .inr (.inl (.inl b))
    | .inr (.inr (.inl o₁)) => .inl (.inr o₁)
    | .inr (.inr (.inr (.inl o₂))) => .inr (.inl (.inr o₂))
    | .inr (.inr (.inr (.inr z))) => .inr (.inr z)
  invFun
    | .inl (.inl a) => .inl a
    | .inl (.inr o₁) => .inr (.inr (.inl o₁))
    | .inr (.inl (.inl b)) => .inr (.inl b)
    | .inr (.inl (.inr o₂)) => .inr (.inr (.inr (.inl o₂)))
    | .inr (.inr z) => .inr (.inr (.inr (.inr z)))
  left_inv := by rintro (a | b | o₁ | o₂ | z) <;> rfl
  right_inv := by rintro ((a | o₁) | (b | o₂) | z) <;> rfl

def reservoirMergeTest (F G : Finset Λ → ℝ)
    (e : ReservoirMergePositions K₁ K₂ I₁ I₂ O₁ O₂ Z ≃ Λ) : ℝ :=
  F (Finset.univ.image (e ∘ Sum.inl)) * G (Finset.univ.image (e ∘ Sum.inr ∘ Sum.inl))

def separateLeftGap (v : Λ → ℝ) (j : ℕ)
    (e : ReservoirMergePositions K₁ K₂ I₁ I₂ O₁ O₂ Z ≃ Λ) : ℝ :=
  orderedPoolGap v j (e ∘ reservoirMergeReindex.symm ∘ Sum.inl)

def separateRightGap (v : Λ → ℝ) (j : ℕ)
    (e : ReservoirMergePositions K₁ K₂ I₁ I₂ O₁ O₂ Z ≃ Λ) : ℝ :=
  orderedPoolGap v j (e ∘ reservoirMergeReindex.symm ∘ Sum.inr ∘ Sum.inl)

/-- The two-list reset expectation in row coordinates equals the separate-pool
expectation in enlarged-reservoir coordinates. -/
theorem separate_pool_test_reindex
    [Nonempty (SeparatePoolOrder K₁ K₂ I₁ I₂ O₁ O₂ Z Λ)]
    (v : Λ → ℝ) (l₁ l₂ t u : ℝ) (F G : Finset Λ → ℝ) :
    let E := jointOrderedAverage (reservoirMergeTest (K₁ := K₁) (K₂ := K₂) (I₁ := I₁) (I₂ := I₂)
      (O₁ := O₁) (O₂ := O₂) (Z := Z) F G)
    (∑ n : Fin (⌊l₁+l₁⌋₊+1), ∑ m : Fin (⌊l₂+l₂⌋₊+1),
      (resetCountMass l₁ n * resetCountMass l₂ m) *
        E ((∏ j ∈ Finset.range n.val, (1+(t/l₁) • separateLeftGap v j)) *
          (∏ j ∈ Finset.range m.val, (1+(u/l₂) • separateRightGap v j)))) =
    separatePoolTest (K₁ := K₁) (K₂ := K₂) (I₁ := I₁) (I₂ := I₂)
      (O₁ := O₁) (O₂ := O₂) (Z := Z) v l₁ l₂ t u F G := by
  intro E
  unfold separatePoolTest
  let P := ReservoirMergePositions K₁ K₂ I₁ I₂ O₁ O₂ Z
  let A (e : P ≃ Λ) := F (Finset.univ.image (e ∘ Sum.inl))
  let B (e : P ≃ Λ) := G (Finset.univ.image (e ∘ Sum.inr ∘ Sum.inl))
  let D (n : Fin (⌊l₁+l₁⌋₊+1)) (e : P ≃ Λ) :=
    ∏ j ∈ Finset.range n.val, (1+(t/l₁)*separateLeftGap v j e)
  let H (m : Fin (⌊l₂+l₂⌋₊+1)) (e : P ≃ Λ) :=
    ∏ j ∈ Finset.range m.val, (1+(u/l₂)*separateRightGap v j e)
  have hE (n : Fin (⌊l₁+l₁⌋₊+1)) (m : Fin (⌊l₂+l₂⌋₊+1)) :
      E ((∏ j ∈ Finset.range n.val, (1+(t/l₁) • separateLeftGap v j)) *
          (∏ j ∈ Finset.range m.val, (1+(u/l₂) • separateRightGap v j))) =
        𝔼 e : P ≃ Λ, (A e*B e)*(D n e*H m e) := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [E, jointOrderedAverage, reservoirMergeTest, A, B, D, H, Finset.prod_apply,
      Pi.mul_apply, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  simp_rw [hE, Finset.mul_expect, ← Finset.expect_sum_comm]
  refine Fintype.expect_equiv (Equiv.equivCongr reservoirMergeReindex (Equiv.refl Λ)) _ _ ?_
  intro e
  change (∑ n : Fin (⌊l₁+l₁⌋₊+1), ∑ m : Fin (⌊l₂+l₂⌋₊+1),
    (resetCountMass l₁ n * resetCountMass l₂ m) * ((A e*B e)*(D n e*H m e))) =
    (A e * ∑ n, resetCountMass l₁ n * D n e) * (B e * ∑ m, resetCountMass l₂ m * H m e)
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by ring

end
end WindowMerge
