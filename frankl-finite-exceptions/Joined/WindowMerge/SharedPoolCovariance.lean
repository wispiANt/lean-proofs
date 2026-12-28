module

public import Joined.WindowMerge.SharedPoolMass
public import Joined.WindowMerge.SplitCovarianceTransfer

@[expose] public section

set_option synthInstance.maxSize 256

namespace WindowMerge

noncomputable section

variable {K₁ K₂ : ℕ} {I₁ I₂ O₁ O₂ Z Λ : Type*}
variable [Fintype I₁] [Fintype I₂] [Fintype O₁] [Fintype O₂] [Fintype Z] [Fintype Λ]
variable [DecidableEq I₁] [DecidableEq I₂] [DecidableEq O₁] [DecidableEq O₂]
variable [DecidableEq Z] [DecidableEq Λ]

/-- Transfer the enlarged-reservoir covariance estimate to the shared-count
density. The two marginal comparisons are included in the error. -/
theorem shared_reservoir_pool_covariance
    [NeZero K₁] [NeZero K₂] [Nonempty (SeparatePoolOrder K₁ K₂ I₁ I₂ O₁ O₂ Z Λ)]
    (v : Λ → ℝ) (l l₁ l₂ t u : ℝ) (F G : Finset Λ → ℝ)
    (a : ℕ → Fin K₁ ⊕ I₁) (b : ℕ → Fin K₂ ⊕ I₂)
    (o : ℕ → ReservoirOutside K₁ K₂ O₁ O₂ Z)
    (hl : 0 < l) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hclip : |t| + |u| ≤ l/18) (hclip₁ : |t| + |u| ≤ l₁/18) (hclip₂ : |t| + |u| ≤ l₂/18)
    (hK₁ : ⌊l₁+l₁⌋₊ ≤ K₁) (hK₂ : ⌊l₂+l₂⌋₊ ≤ K₂)
    (ha : Set.InjOn a (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hb : Set.InjOn b (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (ho : Set.InjOn o (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hA : Fintype.card (PoolPositions K₁ I₁ O₁) < Fintype.card Λ)
    (hB : Fintype.card (PoolPositions K₂ I₂ O₂) < Fintype.card Λ)
    (hF : ∀ T, F T ∈ Set.Icc (0:ℝ) 1) (hG : ∀ T, G T ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ i j, |v i-v j| ≤ 1) :
    let M (F G : Finset Λ → ℝ) := sharedReservoirPoolTest v l t u F G a b o
    let p := M F (fun _ => 1)
    let q := M (fun _ => 1) G
    let A := Fintype.card (PoolPositions K₁ I₁ O₁)
    let B := Fintype.card (PoolPositions K₂ I₂ O₂)
    let N := Fintype.card Λ
    let ρ := Real.sqrt (((A:ℝ)/(N-B:ℕ))*((B:ℝ)/(N-A:ℕ)))
    let ε := Real.exp (-l/12)+Real.exp (-l₁/12)+Real.exp (-l₂/12)
    |M F G-p*q| ≤ ρ*Real.sqrt ((p*(1-p))*(q*(1-q)))+3*ε+2*ρ*Real.sqrt ε := by
  intro M p q A B N ρ ε
  let S := separatePoolTest (K₁ := K₁) (K₂ := K₂) (I₁ := I₁) (I₂ := I₂)
    (O₁ := O₁) (O₂ := O₂) (Z := Z) v l₁ l₂ t u
  have hcompare (F G : Finset Λ → ℝ) (hF : ∀ T, F T ∈ Set.Icc (0:ℝ) 1)
      (hG : ∀ T, G T ∈ Set.Icc (0:ℝ) 1) :
      |M F G-S F G| ≤ ε :=
    reservoir_pool_expectation_compare v l l₁ l₂ t u F G a b o hl hl₁ hl₂ hclip hclip₁ hclip₂
      hK₁ hK₂ ha hb ho (fun T => by rw [abs_of_nonneg (hF T).1]; exact (hF T).2)
      (fun T => by rw [abs_of_nonneg (hG T).1]; exact (hG T).2) hv
  have hones (T : Finset Λ) : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hcl : |t| + |u| ≤ l := by linarith
  have hp : p ∈ Set.Icc (0:ℝ) 1 :=
    shared_reservoir_pool_test_range v l t u F _ a b o hl hcl ha hb ho hF hones hv
  have hq : q ∈ Set.Icc (0:ℝ) 1 :=
    shared_reservoir_pool_test_range v l t u _ G a b o hl hcl ha hb ho hones hG hv
  have ht : |t| ≤ l₁ := by linarith only [hclip₁, abs_nonneg u, hl₁]
  have hu : |u| ≤ l₂ := by linarith only [hclip₂, abs_nonneg t, hl₂]
  obtain ⟨hp', hq', hQ⟩ := separate_pool_covariance (Z := Z) v l₁ l₂ t u F G hl₁ hl₂ ht hu
    hK₁ hK₂ hA hB hF hG hv
  refine split_covariance_transfer p q (M F G) (S F (fun _ => 1)) (S (fun _ => 1) G)
    (S F G) ρ ε (Real.sqrt_nonneg _) (by dsimp [ε]; positivity) hp hq hp' hq'
    (hcompare F _ hF hones) (hcompare _ G hones hG) (hcompare F G hF hG) ?_
  rw [Real.sqrt_mul (mul_nonneg hp'.1 (sub_nonneg.mpr hp'.2))]
  simpa only [S, ρ, A, B, N, mul_assoc] using hQ

end
end WindowMerge
