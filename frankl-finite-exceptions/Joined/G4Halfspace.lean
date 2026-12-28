module

public import Joined.Components
public import Joined.G4Half.Stable
public import Joined.ZeroSumSizes

@[expose] public section

/-! For G4 the carrier has Gaussian mass tending to one half. Stability
at the fixed sizes three and four gives a direction uniformly as the
number of rows increases. -/

open Set MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace symmDiff

noncomputable section

namespace Diffuse

theorem gaussian_near_half_fixed_sizes :
    ∃ C α ε₀ : ℝ, 0 < C ∧ 0 < α ∧ 0 < ε₀ ∧
    ∀ (M r : ℕ) (A : Set (Vec M)), 6 ≤ r → MeasurableSet A →
      (∀ x : Fin r → Vec M, (∀ i, x i ∈ A) → ∑ i, x i ≠ 0) →
      ∀ e : ℝ, 0 < e → e ≤ ε₀ → 1/2-e ≤ (stdGaussian (Vec M)).real A →
      ∃ v : Vec M, ‖v‖ = 1 ∧
        (stdGaussian (Vec M)).real (A ∆ {x | 0 < ⟪v,x⟫}) ≤ C*e^α ∧
        ∀ w : Vec M, (∀ x ∈ A, ∀ t : ℝ, 0 ≤ t → x+t • w ∈ A) → 0 ≤ ⟪v,w⟫ := by
  obtain ⟨C₃,α₃,e₃,hC₃,hα₃,he₃,h₃⟩ := HalfBound.stable (r := 3) (by norm_num)
  obtain ⟨C₄,α₄,e₄,hC₄,hα₄,he₄,h₄⟩ := HalfBound.stable (r := 4) (by norm_num)
  refine ⟨max C₃ C₄,min α₃ α₄,min 1 (min e₃ e₄),hC₃.trans_le (le_max_left _ _),
    lt_min hα₃ hα₄,lt_min zero_lt_one (lt_min he₃ he₄),?_⟩
  intro M r A hr hAm hzero e he hec hAmass
  have h₁ : e ≤ 1 := hec.trans (min_le_left _ _)
  have hpow (α : ℝ) (hα : min α₃ α₄ ≤ α) : e^α ≤ e^(min α₃ α₄) :=
    Real.rpow_le_rpow_of_exponent_ge he h₁ hα
  have hn : ¬ HasZeroSumOfSize A r := by
    rintro ⟨x,hx,hs⟩
    exact hzero x hx hs
  rcases zero_sum_three_or_four_obstruction A r hr hn with h|h
  · obtain ⟨v,hv,ha,hdir⟩ := h₃ (Vec M) A hAm
      (fun x hx hs => h ⟨x,hx,hs⟩) e he ((hec.trans (min_le_right _ _)).trans (min_le_left _ _)) hAmass
    exact ⟨v,hv,ha.trans (mul_le_mul (le_max_left _ _) (hpow _ (min_le_left _ _))
      (Real.rpow_nonneg he.le _) (hC₃.le.trans (le_max_left _ _))),hdir⟩
  · obtain ⟨v,hv,ha,hdir⟩ := h₄ (Vec M) A hAm
      (fun x hx hs => h ⟨x,hx,hs⟩) e he ((hec.trans (min_le_right _ _)).trans (min_le_right _ _)) hAmass
    exact ⟨v,hv,ha.trans (mul_le_mul (le_max_right _ _) (hpow _ (min_le_right _ _))
      (Real.rpow_nonneg he.le _) (hC₄.le.trans (le_max_right _ _))),hdir⟩

theorem gaussian_section_stable_direction {M : ℕ} (hM : 0 < M)
    (D : Finset (Finset (Fin M))) (a σ : ℝ) (hσ : 0 ≤ σ) (e : ℕ → ℝ)
    (h : Vec M) (B : Set (Vec M)) (v : Vec M)
    (hv : ∀ w : Vec M, (∀ x ∈ enlargedSection (gaussianSection D a σ e) h B,
      ∀ t : ℝ, 0 ≤ t → x+t • w ∈ enlargedSection (gaussianSection D a σ e) h B) → 0 ≤ ⟪v,w⟫) :
    Monotone v.ofLp ∧ ∑ i, v i = 0 := by
  have hdir (w : Vec M) (hw : ∀ y ≤ M, ⟪prefixVec M y,w⟫ ≤ 0) : 0 ≤ ⟪v,w⟫ := by
    apply hv
    intro x hx t ht
    exact enlargedSection_add D a σ e (t • w) h B hσ
      (fun y hy => by rw [real_inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos ht (hw y hy)) x hx
  constructor
  · intro i j hij
    rcases hij.eq_or_lt with rfl|hij
    · exact le_rfl
    have hw := hdir (EuclideanSpace.single j 1 - EuclideanSpace.single i 1)
      (fun y _ => prefixVec_shift_nonpos (y := y) hij)
    rw [inner_sub_right] at hw
    simpa [EuclideanSpace.inner_single_right,sub_nonneg] using hw
  · have h₁ := hdir (WithLp.toLp 2 (fun _ : Fin M => (1:ℝ))) (fun y hy => by
      rw [prefixVec_inner_const hM hy])
    have h₂ := hdir (WithLp.toLp 2 (fun _ : Fin M => (-1:ℝ))) (fun y hy => by
      rw [prefixVec_inner_const hM hy])
    rw [PiLp.inner_apply] at h₁ h₂
    simp only [RCLike.inner_apply',conj_trivial,WithLp.ofLp_toLp,one_mul,neg_one_mul,
      mul_one,mul_neg,Finset.sum_neg_distrib] at h₁ h₂
    linarith

end Diffuse
