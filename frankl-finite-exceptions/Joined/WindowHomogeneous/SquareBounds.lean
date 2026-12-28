module

public import Joined.WindowHomogeneous.RowSquare

@[expose] public section

/-! (16.2) for one row, for every cutoff `T` on the space of `V₀`. -/

namespace WindowHomogeneous

open Finset WindowMerge MeasureTheory Filter
open scoped BigOperators Topology

variable {d m N : ℕ} [NeZero d] {v : Fin N → ℝ} {τ R : ℝ}

/-- `f₀` is a shifted test that differs from the threshold only on `|V| ≤ 1`, with values in
`[0,1]`. Shift-monotonicity enters only through the existence of `T`. -/
structure LeafTest (v : Fin N → ℝ) (f : Finset (Fin N) → ℝ) : Prop where
  low : ∀ U, 0 ≤ f U
  high : ∀ U, f U ≤ 1
  off : ∀ U, 1 < |∑ i ∈ U, v i| → f U = thresholdTest v U

theorem threshold_shift (v : Fin N → ℝ) : ShiftUp d v (thresholdTest v) := by
  intro U _ x hx y hy hxy
  have h₁ : ∑ i ∈ insert y (U.erase x), v i = ∑ i ∈ U, v i+(v y-v x) := by
    rw [sum_insert (fun h => hy (mem_of_mem_erase h)),← add_sum_erase U v hx]; ring
  unfold thresholdTest
  rw [h₁]
  split_ifs <;> first | exact le_rfl | (exfalso; linarith) | norm_num

theorem threshold_bounds (v : Fin N → ℝ) (U : Finset (Fin N)) :
    0 ≤ thresholdTest v U ∧ thresholdTest v U ≤ 1 := by
  unfold thresholdTest; split_ifs <;> norm_num

theorem LeafTest.diff {f : Finset (Fin N) → ℝ} (h : LeafTest v f) :
    (∀ U, |f U-thresholdTest v U| ≤ 1) ∧
      ∀ U, 1 < |∑ i ∈ U, v i| → f U-thresholdTest v U = 0 := by
  refine ⟨fun U => ?_,fun U hU => by rw [h.off U hU,sub_self]⟩
  have := threshold_bounds v U; have := h.low U; have := h.high U
  rw [abs_le]; constructor <;> linarith

/-- `-e₀V = |e₀||V|`. -/
theorem LeafTest.sign {f : Finset (Fin N) → ℝ} (h : LeafTest v f) (U : Finset (Fin N)) :
    (f U-thresholdTest v U)*(∑ i ∈ U, v i) =
      -(|f U-thresholdTest v U| * |∑ i ∈ U, v i|) := by
  have h₁ := h.low U; have h₂ := h.high U
  unfold thresholdTest
  split_ifs with hV
  · rw [abs_of_nonneg hV,abs_of_nonpos (by linarith : f U-1 ≤ 0)]; ring
  · rw [abs_of_neg (not_le.mp hV),abs_of_nonneg (by linarith : 0 ≤ f U-0)]; ring

/-- `𝖣₀`. -/
noncomputable def rowGap (d m : ℕ) (v : Fin N → ℝ) (f : Finset (Fin N) → ℝ) : ℝ :=
  setMean d m fun U => |f U-thresholdTest v U| * |∑ i ∈ U, v i|

/-- `c_σ`. -/
noncomputable def rowConst (d N : ℕ) : ℝ := Real.sqrt (2*Real.pi*(rowSigma d N)^2)

theorem rowMass_bounds (h : RowScores d m N v τ) {V : ℝ} (hV : |V| ≤ 1) :
    rowConst d N ≤ rowMass d N V ∧ rowMass d N V ≤ 3*rowConst d N := by
  obtain ⟨r₁,r₂,-,r₄⟩ := rowSigma_facts h
  have hσ : 0 < (rowSigma d N)^2 := by linarith
  refine ⟨le_tiltMass hσ V,(tiltMass_le (by linarith) hV).trans ?_⟩
  have h₁ : V^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hV
  have h₂ : 0 ≤ rowConst d N := Real.sqrt_nonneg _
  change rowConst d N*(1+2*V^2) ≤ _
  nlinarith

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {L : Ω → ℕ} {U₀ : Ω → Finset (Fin N)} {T : Ω → ℝ}

theorem read_square_nonneg (S : RowSetup d m N v τ R) :
    0 ≤ R^2+setMean d m (fun U => (∑ i ∈ U, v i)^2)+
      ∫ s in (-R)..R, gain d m v s (thresholdTest v) := by
  have hR : 0 ≤ R := by linarith [S.large]
  have h₁ := S.ok (s := R) (by rw [abs_of_nonneg hR])
  rw [abs_of_nonneg hR] at h₁
  rw [← (cutoff_read S.scores hR h₁ (threshold_shift v) (fun U _ => (threshold_bounds v U).1)
    fun U _ => (threshold_bounds v U).2).square S.scores]
  exact integral_nonneg fun _ => sq_nonneg _

/-- (16.2) for a row, uniformly over rows with small `τ`:
`2c_σ𝖣₀-Cτ((E e₀²)^{1/4}+τ) ≤ E(T-V₀)² ≤ 6c_σ𝖣₀+Cτ`. -/
theorem row_square {R₀ : ℝ} (hR₀ : 36 ≤ R₀) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
    ∀ {d m N : ℕ} [NeZero d] {v : Fin N → ℝ}, RowScores d m N v τ →
      ∀ f : Finset (Fin N) → ℝ, LeafTest v f →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L : Ω → ℕ}
        {U₀ : Ω → Finset (Fin N)} {T : Ω → ℝ}, CutoffRead d m v (winR R₀ τ) f μ L U₀ T →
      2*rowConst d N*rowGap d m v f-C*τ*(root d m (fun U => f U-thresholdTest v U)+τ) ≤
          ∫ ω, (T ω-∑ i ∈ U₀ ω, v i)^2 ∂μ ∧
        ∫ ω, (T ω-∑ i ∈ U₀ ω, v i)^2 ∂μ ≤ 6*rowConst d N*rowGap d m v f+C*τ := by
  obtain ⟨C₁,hC₁,k₁⟩ := gain_integral hR₀
  obtain ⟨t,ht,k₂⟩ := setup_winR hR₀
  refine ⟨2*C₁+800000*Real.exp 36,by have := Real.exp_pos 36; linarith,?_⟩
  filter_upwards [k₁,Ioo_mem_nhdsGT ht,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)]
    with τ h₁ hτ hτ₁ d m N _ v h f hf Ω _ μ L U₀ T hT
  have S := k₂ τ hτ.1 hτ.2 h
  have := h.nonempty
  have hτ₀ := h.pos
  obtain ⟨g₁,g₂⟩ := hf.diff
  have h₂ := h₁ h _ g₁ g₂
  have h₃ := threshold_square S
  have h₄ := read_square_nonneg S
  have cg := gain_continuous (d := d) (m := m) v
  have h₅ : ∫ s in (-winR R₀ τ)..winR R₀ τ, gain d m v s (fun U => f U-thresholdTest v U) =
      (∫ s in (-winR R₀ τ)..winR R₀ τ, gain d m v s f)-
        ∫ s in (-winR R₀ τ)..winR R₀ τ, gain d m v s (thresholdTest v) := by
    simp only [gain_sub]
    exact intervalIntegral.integral_sub ((cg _).intervalIntegrable _ _)
      ((cg _).intervalIntegrable _ _)
  rw [h₅] at h₂
  have h₆ : root d m (fun U => f U-thresholdTest v U) ≤ 1 := by
    unfold root
    refine Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr ?_)
    refine (setMean_mono fun U => ?_).trans_eq (setMean_const (1:ℝ))
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (g₁ U)
  have h₇ := root_nonneg (d := d) (m := m) fun U => f U-thresholdTest v U
  have h₈ : rowConst d N*rowGap d m v f ≤ -setMean d m (fun U =>
        (f U-thresholdTest v U)*(∑ i ∈ U, v i)*rowMass d N (∑ i ∈ U, v i)) ∧
      -setMean d m (fun U => (f U-thresholdTest v U)*(∑ i ∈ U, v i)*rowMass d N (∑ i ∈ U, v i)) ≤
        3*rowConst d N*rowGap d m v f := by
    have e : -setMean d m (fun U =>
        (f U-thresholdTest v U)*(∑ i ∈ U, v i)*rowMass d N (∑ i ∈ U, v i)) =
        setMean d m (fun U => rowMass d N (∑ i ∈ U, v i)*
          (|f U-thresholdTest v U| * |∑ i ∈ U, v i|)) := by
      have := setMean_mul (d := d) (m := m) (-1) fun U =>
        (f U-thresholdTest v U)*(∑ i ∈ U, v i)*rowMass d N (∑ i ∈ U, v i)
      rw [← neg_one_mul,← this]
      congr 1; funext U; rw [hf.sign U]; ring
    rw [e]; unfold rowGap
    rw [← setMean_mul,← setMean_mul]
    constructor <;> refine setMean_mono fun U => ?_
    all_goals
      by_cases hV : 1 < |∑ i ∈ U, v i|
      · rw [g₂ U hV]; simp
      · obtain ⟨m₁,m₂⟩ := rowMass_bounds h (not_lt.mp hV)
        first
          | exact mul_le_mul_of_nonneg_right m₁ (by positivity)
          | exact mul_le_mul_of_nonneg_right m₂ (by positivity)
  rw [hT.square h]
  generalize setMean d m (fun U =>
    (f U-thresholdTest v U)*(∑ i ∈ U, v i)*rowMass d N (∑ i ∈ U, v i)) = I at h₂ h₈
  generalize root d m (fun U => f U-thresholdTest v U) = ρ at h₂ h₆ h₇ ⊢
  have b := abs_le.mp h₂
  have b₁ : 0 ≤ C₁*τ*(ρ+τ) := by positivity
  have b₂ : C₁*τ*(ρ+τ) ≤ 2*C₁*τ := by nlinarith [hτ₁.2,mul_pos (by linarith : 0 < C₁) hτ₀]
  have b₃ : 0 ≤ 800000*Real.exp 36*τ*(ρ+τ) := by positivity
  constructor <;> linarith

end
end WindowHomogeneous
