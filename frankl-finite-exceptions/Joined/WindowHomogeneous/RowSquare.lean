module

public import Joined.WindowHomogeneous.RootDecay

@[expose] public section

/-! `∫gain(e) = -2E[eVW]+o(τ)`, the main term of (16.2). -/

namespace WindowHomogeneous

open Finset WindowMerge MeasureTheory Filter
open scoped BigOperators Topology

variable {d m N : ℕ} [NeZero d] {v : Fin N → ℝ} {τ R s : ℝ}

theorem root_nonneg (e : Finset (Fin N) → ℝ) : 0 ≤ root d m e := Real.sqrt_nonneg _

theorem second_le_root [Nonempty (RowPos d m ≃ Fin N)] {e g : Finset (Fin N) → ℝ}
    (he : ∀ U, |e U| ≤ 1) (hg : ∀ U, |g U| ≤ |e U|) :
    Real.sqrt (setMean d m fun U => (g U)^2) ≤ root d m e := by
  have q₀ : 0 ≤ setMean d m (fun U => (e U)^2) := setMean_nonneg fun U => sq_nonneg _
  have q₁ : setMean d m (fun U => (e U)^2) ≤ 1 := (setMean_mono fun U => by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (he U)).trans_eq (setMean_const _)
  have q₂ : Real.sqrt (setMean d m fun U => (e U)^2) ≤ 1 := Real.sqrt_le_one.mpr q₁
  refine (Real.sqrt_le_sqrt (setMean_mono fun U => sq_le_sq.mpr (hg U))).trans ?_
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [Real.sqrt_nonneg (setMean d m fun U => (e U)^2)]

omit [NeZero d] in
theorem path_error {g r q : ℝ → ℝ} (hg : Continuous g) (hr : Continuous r) (hR : 0 ≤ R)
    {A C ρ : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (h₁ : ∀ s, |s| ≤ R → |g s+r s| ≤ A*((1+|s|)*q s))
    (h₂ : ∀ s, |s| ≤ R → (1+|s|)*q s ≤ C*Real.exp (-(1/32)*s^2)*ρ) :
    |(∫ s in (-R)..R, g s)+∫ s in (-R)..R, r s| ≤
      A*(C*(∫ s : ℝ, Real.exp (-(1/32)*s^2))*ρ) := by
  rw [← intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hr.intervalIntegrable _ _)]
  refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
  calc _ ≤ ∫ s in (-R)..R, A*(C*Real.exp (-(1/32)*s^2)*ρ) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((hg.add hr).abs.intervalIntegrable _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
        exact (h₁ s (abs_le.mpr hs)).trans
          (mul_le_mul_of_nonneg_left (h₂ s (abs_le.mpr hs)) hA)
    _ = A*∫ s in (-R)..R, C*Real.exp (-(1/32)*s^2)*ρ := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (root_integral hR hC hρ) hA

theorem gain_error (S : RowSetup d m N v τ R) {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (e : Finset (Fin N) → ℝ) (he : ∀ s, |s| ≤ R →
      (1+|s|)*Real.sqrt (rowMean d m v (rowRate d) s fun U => (e U)^2) ≤
        C*Real.exp (-(1/32)*s^2)*ρ) :
    |(∫ s in (-R)..R, gain d m v s e)+
      2*∫ s in (-R)..R, rowMean d m v (rowRate d) s (fun U => e U*∑ i ∈ U, v i)| ≤
      38*τ*(C*(∫ s : ℝ, Real.exp (-(1/32)*s^2))*ρ) := by
  have hR : 0 ≤ R := by linarith [S.large]
  have hτ₀ := S.scores.pos
  have cr₀ := rowMean_continuous (d := d) (m := m) v (fun U => e U*∑ i ∈ U, v i)
  have cr : Continuous fun s => 2*rowMean d m v (rowRate d) s (fun U => e U*∑ i ∈ U, v i) :=
    continuous_const.mul cr₀
  have cg := gain_continuous (d := d) (m := m) v e
  rw [← intervalIntegral.integral_const_mul]
  refine path_error (g := fun s => gain d m v s e)
    (r := fun s => 2*rowMean d m v (rowRate d) s (fun U => e U*∑ i ∈ U, v i))
    (q := fun s => Real.sqrt (rowMean d m v (rowRate d) s fun U => (e U)^2))
    cg cr hR (by linarith) hC hρ (fun s hs => ?_) he
  refine (gain_translate S.scores (S.ok hs) e).trans ?_
  have h₄ := Real.sqrt_nonneg (rowMean d m v (rowRate d) s fun U => (e U)^2)
  generalize Real.sqrt (rowMean d m v (rowRate d) s fun U => (e U)^2) = q at h₄ ⊢
  have := mul_nonneg hτ₀.le h₄
  linarith

/-- `W(V)`. -/
noncomputable def rowMass (d N : ℕ) (V : ℝ) : ℝ := tiltMass ((rowSigma d N)^2) V

/-- `∫gain(e) = -2E[eVW]+O(τ(E e²)^{1/4}+τ²)`. -/
theorem gain_integral {R₀ : ℝ} (hR₀ : 36 ≤ R₀) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
    ∀ {d m N : ℕ} [NeZero d] {v : Fin N → ℝ}, RowScores d m N v τ →
      ∀ e : Finset (Fin N) → ℝ, (∀ U, |e U| ≤ 1) → (∀ U, 1 < |∑ i ∈ U, v i| → e U = 0) →
      |(∫ s in (-winR R₀ τ)..winR R₀ τ, gain d m v s e)+
          2*setMean d m (fun U => e U*(∑ i ∈ U, v i)*rowMass d N (∑ i ∈ U, v i))| ≤
        C*τ*(root d m e+τ) := by
  obtain ⟨C₁,hC₁,k₁⟩ := root_decay R₀
  obtain ⟨C₂,hC₂,k₂⟩ := window_integral (R₀ := R₀) (by linarith)
  obtain ⟨t,ht,k₃⟩ := setup_winR hR₀
  set K := ∫ s : ℝ, Real.exp (-(1/32)*s^2) with hK
  have hK₀ : 0 ≤ K := integral_nonneg fun s => (Real.exp_pos _).le
  refine ⟨38*(C₁*K)+2*C₂,by nlinarith [mul_nonneg (by linarith : 0 ≤ C₁) hK₀],?_⟩
  filter_upwards [k₁,k₂,Ioo_mem_nhdsGT ht] with τ h₁ h₂ hτ d m N _ v h e he hs
  have S := k₃ τ hτ.1 hτ.2 h
  have := h.nonempty
  have hτ₀ := h.pos
  have hρ₀ := root_nonneg (d := d) (m := m) e
  have b₁ := gain_error S (by linarith : 0 ≤ C₁) hρ₀ e fun s hs₁ => h₁ h s hs₁ e he hs
  have hF (U : Finset (Fin N)) : |e U*∑ i ∈ U, v i| ≤ |e U| := by
    by_cases hV : 1 < |∑ i ∈ U, v i|
    · rw [hs U hV]; simp
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (not_lt.mp hV)
  have b₂ := h₂ h (fun U => e U*∑ i ∈ U, v i) (fun U => (hF U).trans (he U))
    (fun U hU => by rw [hs U hU,zero_mul]) (fun _ => 1) continuous_const
    (fun s => by rw [abs_one]; linarith [abs_nonneg s])
  simp only [one_mul] at b₂
  have hσ : 0 < (rowSigma d N)^2 := by
    obtain ⟨-,-,-,r₄⟩ := rowSigma_facts h; linarith
  have e₁ (U : Finset (Fin N)) : ∫ s, rowTilt d v s U = rowMass d N (∑ i ∈ U, v i) :=
    integral_tilt hσ _
  simp only [e₁] at b₂
  have b₃ := second_le_root (d := d) (m := m) he hF
  have b₄ : C₂*(τ*Real.sqrt (setMean d m fun U => (e U*∑ i ∈ U, v i)^2)+τ^2) ≤
      C₂*(τ*root d m e+τ^2) := by gcongr
  have b₅ := b₂.trans b₄
  rw [← hK] at b₁
  clear h₁ h₂ k₁ k₂ k₃ S
  generalize (∫ s in (-winR R₀ τ)..winR R₀ τ, gain d m v s e) = I₁ at *
  generalize (∫ s in (-winR R₀ τ)..winR R₀ τ,
    rowMean d m v (rowRate d) s (fun U => e U*∑ i ∈ U, v i)) = I₂ at *
  generalize setMean d m (fun U => e U*(∑ i ∈ U, v i)*rowMass d N (∑ i ∈ U, v i)) = I₃ at *
  generalize root d m e = ρ at *
  have e₂ : I₁+2*I₃ = (I₁+2*I₂)-2*(I₂-I₃) := by ring
  rw [e₂]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_two]
  have b₆ : 0 ≤ 38*(C₁*K)*τ^2 := by positivity
  calc _ ≤ 38*τ*(C₁*K*ρ)+2*(C₂*(τ*ρ+τ^2)) := add_le_add b₁ (by linarith)
    _ ≤ 38*τ*(C₁*K*ρ)+2*(C₂*(τ*ρ+τ^2))+38*(C₁*K)*τ^2 := by linarith
    _ = _ := by ring

end WindowHomogeneous
