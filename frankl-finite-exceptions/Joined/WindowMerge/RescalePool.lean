module

public import Joined.WindowMerge.PoolSampling
public import Joined.WindowMerge.SharedPoolCovariance

@[expose] public section

namespace WindowMerge
noncomputable section

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

theorem rescaled_score_range (v : Λ → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (hv : ∀ i j, |v i-v j| ≤ σ) (i j : Λ) : |v i/σ-v j/σ| ≤ 1 := by
  rw [← sub_div,abs_div,abs_of_pos hσ,div_le_iff₀ hσ,one_mul]
  exact hv i j

private theorem scale_slot (v : Λ → ℝ) (σ : ℝ) (hσ : 0 < σ) (l t : ℝ) (x y : Λ) :
    σ*t/l*(v x/σ-v y/σ) = t/l*(v x-v y) := by
  rw [← sub_div,mul_div_assoc]
  field_simp

theorem tilted_pool_rescale {K : ℕ} {I O : Type*} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] (v : Λ → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (l t : ℝ) (f : Finset Λ → ℝ) :
    tiltedPoolExpect (K := K) (I := I) (O := O) (fun i => v i/σ) l (σ*t) f =
    tiltedPoolExpect (K := K) (I := I) (O := O) v l t f := by
  have he (j : ℕ) : (σ*t/l) • poolSlot (K := K) (I := I) (O := O) (fun i => v i/σ) j =
      (t/l) • poolSlot v j := by
    funext e
    simp only [Pi.smul_apply,smul_eq_mul,poolSlot]
    split
    · exact scale_slot v σ hσ l t _ _
    · simp
  simp only [tiltedPoolExpect,he]

variable {K₁ K₂ : ℕ} {I₁ I₂ O₁ O₂ Z : Type*}
variable [Fintype I₁] [Fintype I₂] [Fintype O₁] [Fintype O₂] [Fintype Z]
variable [DecidableEq I₁] [DecidableEq I₂] [DecidableEq O₁] [DecidableEq O₂] [DecidableEq Z]

theorem shared_pool_rescale (v : Λ → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (l t u : ℝ) (F G : Finset Λ → ℝ)
    (a : ℕ → Fin K₁ ⊕ I₁) (b : ℕ → Fin K₂ ⊕ I₂)
    (o : ℕ → ReservoirOutside K₁ K₂ O₁ O₂ Z) :
    sharedReservoirPoolTest (fun i => v i/σ) l (σ*t) (σ*u) F G a b o =
      sharedReservoirPoolTest v l t u F G a b o := by
  unfold sharedReservoirPoolTest
  apply Finset.sum_congr rfl
  intro n _
  congr 2
  apply Finset.prod_congr rfl
  intro j _
  funext e
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,scale_slot v σ hσ]

end
end WindowMerge
