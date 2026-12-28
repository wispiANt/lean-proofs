module

public import Joined.WindowHomogeneous.LinearPath

@[expose] public section

/-! (16.3) for one row, jointly with the count `L`. -/

namespace WindowHomogeneous

open Finset WindowMerge MeasureTheory Filter
open scoped BigOperators Topology

variable {d m N : ℕ} [NeZero d] {v : Fin N → ℝ} {τ R s : ℝ}

/-- `P` bounds the squared norm of the projection of `e` on constants and linear statistics. -/
def LinearBound (d m : ℕ) (e : Finset (Fin N) → ℝ) (P : ℝ) : Prop :=
  ∀ (a : ℝ) (w : Fin N → ℝ), ∑ x, w x = 0 → (setMean d m fun U => e U*(a+∑ i ∈ U, w i))^2 ≤
    P*setMean d m fun U => (a+∑ i ∈ U, w i)^2

theorem rowConst_le (h : RowScores d m N v τ) : 0 ≤ rowConst d N ∧ rowConst d N ≤ 3 := by
  obtain ⟨r₁,r₂,-,-⟩ := rowSigma_facts h
  refine ⟨Real.sqrt_nonneg _,Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩⟩
  have h₁ : (rowSigma d N)^2 ≤ 1 := pow_le_one₀ (by linarith) r₂
  nlinarith [Real.pi_lt_four,Real.pi_pos]

theorem mass_error (h : RowScores d m N v τ) {V : ℝ} (hV : |V| ≤ 1) :
    |rowMass d N V-rowConst d N| ≤ 6*V^2 := by
  obtain ⟨r₁,r₂,-,r₄⟩ := rowSigma_facts h
  have hσ : 0 < (rowSigma d N)^2 := by linarith
  have h₁ : rowConst d N ≤ rowMass d N V := le_tiltMass hσ V
  have h₂ : rowMass d N V ≤ rowConst d N*(1+2*V^2) := tiltMass_le (by linarith) hV
  have h₃ := (rowConst_le h).2
  rw [abs_of_nonneg (by linarith)]
  nlinarith [sq_nonneg V]

/-- `E_n E[eY_n] ≤ √P‖Y‖`. -/
theorem projection_count (h : RowScores d m N v τ) {e : Finset (Fin N) → ℝ} {P : ℝ} (hP₀ : 0 ≤ P)
    (hP : LinearBound d m e P) (a : ℕ → ℝ) {g : ℕ → Fin N → ℝ} (hg : ∀ n, ∑ x, g n x = 0) :
    |cntMean d m fun n U => e U*affine a g n U| ≤
      Real.sqrt P*Real.sqrt (cntMean d m fun n U => (affine a g n U)^2) := by
  have := h.nonempty
  let b : ℕ → ℝ := fun n => Real.sqrt (setMean d m fun U => (affine a g n U)^2)
  have hn (n : ℕ) : 0 ≤ setMean d m fun U => (affine a g n U)^2 :=
    setMean_nonneg fun _ => sq_nonneg _
  have h₁ (n : ℕ) : |setMean d m fun U => e U*affine a g n U| ≤ Real.sqrt P*b n := by
    simp only [b]
    rw [← Real.sqrt_mul hP₀]
    exact Real.abs_le_sqrt (hP (a n) (g n) (hg n))
  have h₂ : |cntMean d m fun n U => e U*affine a g n U| ≤
      cntMean d m fun n (_ : Finset (Fin N)) => Real.sqrt P*|b n| := by
    unfold cntMean
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
    have hr := reset_count_mass_nonneg (rowRate d) rowRate_pos.le n
    rw [abs_mul,abs_of_nonneg hr,setMean_const,abs_of_nonneg (Real.sqrt_nonneg _ : 0 ≤ b n)]
    exact mul_le_mul_of_nonneg_left (h₁ n) hr
  refine h₂.trans ?_
  rw [cntMean_mul]
  refine mul_le_mul_of_nonneg_left ((cnt_abs_le fun n (_ : Finset (Fin N)) => b n).trans_eq ?_) (Real.sqrt_nonneg _)
  congr 1
  unfold cntMean
  refine sum_congr rfl fun n _ => ?_
  rw [setMean_const]; simp only [b]; rw [Real.sq_sqrt (hn n)]

/-- `E[eWY] ≤ C(√P+(δ³𝖣₀)^{1/2})‖X‖`. -/
theorem main_term (h : RowScores d m N v τ) {f : Finset (Fin N) → ℝ} (hf : LeafTest v f) {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hδ : ∀ U, δ < |∑ i ∈ U, v i| → f U = thresholdTest v U) {P : ℝ} (hP₀ : 0 ≤ P)
    (hP : LinearBound d m (fun U => f U-thresholdTest v U) P) (a : ℕ → ℝ)
    {g : ℕ → Fin N → ℝ} (hg : ∀ n, ∑ x, g n x = 0) :
    |cntMean d m fun n U => (f U-thresholdTest v U)*rowMass d N (∑ i ∈ U, v i)*
        tiltedLinear d v a g n U| ≤
      30*(Real.sqrt P+Real.sqrt (δ^3*rowGap d m v f))*
        Real.sqrt (cntMean d m fun n U => (affine a g n U)^2) := by
  have := h.nonempty
  set e : Finset (Fin N) → ℝ := fun U => f U-thresholdTest v U with he
  set A := cntMean d m fun n U => (affine a g n U)^2 with hA
  have hA₀ : 0 ≤ A := cntMean_nonneg fun _ _ => sq_nonneg _
  have hc := rowConst_le h
  have hY : Real.sqrt (cntMean d m fun n U => (tiltedLinear d v a g n U)^2) ≤
      5*Real.sqrt A := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,(tilted_square h a hg).trans ?_⟩
    rw [mul_pow,Real.sq_sqrt hA₀]; linarith
  have hsum (n : ℕ) : ∑ x, (g n x-drift d v g n*v x) = 0 := by
    rw [sum_sub_distrib,← mul_sum,hg n,h.sum]; ring
  have h₁ := projection_count h hP₀ hP a hsum
  change |cntMean d m fun n U => e U*tiltedLinear d v a g n U| ≤ Real.sqrt P*
    Real.sqrt (cntMean d m fun n U => (tiltedLinear d v a g n U)^2) at h₁
  have h₂ := cntMean_cauchy (d := d) (m := m)
    (fun _ U => e U*(rowMass d N (∑ i ∈ U, v i)-rowConst d N)) (tiltedLinear d v a g)
  have h₃ : Real.sqrt (cntMean d m fun _ U =>
      (e U*(rowMass d N (∑ i ∈ U, v i)-rowConst d N))^2) ≤
      6*Real.sqrt (δ^3*rowGap d m v f) := by
    have hD : 0 ≤ rowGap d m v f :=
      setMean_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have e₁ := cntMean_one (d := d) (m := m) fun U : Finset (Fin N) =>
      (e U*(rowMass d N (∑ i ∈ U, v i)-rowConst d N))^2
    rw [e₁]; unfold rowGap
    rw [← mul_assoc,← setMean_mul]
    refine setMean_mono fun U => ?_
    by_cases hV : δ < |∑ i ∈ U, v i|
    · simp only [he]; rw [hδ U hV]; simp
    · have hV := not_lt.mp hV
      set V := ∑ i ∈ U, v i
      have h₄ := mass_error h (hV.trans hδ₁)
      have h₅ := hf.diff.1 U
      change |e U| ≤ 1 at h₅
      change _ ≤ 6^2*δ^3*(|e U| * |V|)
      have h₆ : (rowMass d N V-rowConst d N)^2 ≤ (6*V^2)^2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h₄ 2
      have h₇ : (e U)^2 ≤ |e U| := by rw [← sq_abs]; nlinarith [abs_nonneg (e U)]
      have h₈ : V^4 ≤ δ^3*|V| := by
        have : V^4 = |V|^3*|V| := by
          rw [← pow_succ]; exact (Even.pow_abs (by decide) V).symm
        rw [this]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hV 3) (abs_nonneg _)
      calc _ = (e U)^2*(rowMass d N V-rowConst d N)^2 := by ring
        _ ≤ |e U| *(6*V^2)^2 := mul_le_mul h₇ h₆ (sq_nonneg _) (abs_nonneg _)
        _ = 36*(|e U| *V^4) := by ring
        _ ≤ 36*(|e U| *(δ^3*|V|)) := by gcongr
        _ = _ := by ring
  have h₄ : cntMean d m (fun n U => e U*rowMass d N (∑ i ∈ U, v i)*tiltedLinear d v a g n U) =
      rowConst d N*cntMean d m (fun n U => e U*tiltedLinear d v a g n U)+
        cntMean d m (fun n U => e U*(rowMass d N (∑ i ∈ U, v i)-rowConst d N)*
          tiltedLinear d v a g n U) := by
    rw [← cntMean_mul,← cntMean_add]; congr 1; funext n U; ring
  rw [h₄]
  have h₅ := h₂.trans (mul_le_mul h₃ hY (Real.sqrt_nonneg _) (by positivity))
  have h₆ := h₁.trans (mul_le_mul_of_nonneg_left hY (Real.sqrt_nonneg _))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hc.1]
  have h₇ := mul_le_mul hc.2 h₆ (abs_nonneg _) (by norm_num)
  have h₈ : 0 ≤ Real.sqrt P*Real.sqrt A := by positivity
  linarith

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {L : Ω → ℕ} {U₀ : Ω → Finset (Fin N)} {T : Ω → ℝ} {f : Finset (Fin N) → ℝ}

/-- Cauchy's inequality for `X(L,A)` and `T-V₀`. -/
theorem CutoffRead.cauchy (h : CutoffRead d m v R f μ L U₀ T) (X : ℕ → Finset (Fin N) → ℝ) :
    |∫ ω, X (L ω) (U₀ ω)*(T ω-∑ i ∈ U₀ ω, v i) ∂μ| ≤
      Real.sqrt (cntMean d m fun n U => (X n U)^2)*
        Real.sqrt (∫ ω, (T ω-∑ i ∈ U₀ ω, v i)^2 ∂μ) := by
  have := h.prob
  have i₁ := h.integrable (fun n U => (X n U)^2) (Ψ := fun _ => 1) continuous_const
  have i₂ := (h.integrable X (Ψ := fun s => s) continuous_id).sub
    (h.integrable (fun n U => X n U*∑ i ∈ U, v i) (Ψ := fun _ => 1) continuous_const)
  have i₃ := ((h.integrable (fun _ _ => 1) (Ψ := fun s => s^2) (by fun_prop)).sub
    ((h.integrable (fun _ U => ∑ i ∈ U, v i) (Ψ := fun s => s) continuous_id).const_mul 2)).add
    (h.integrable (fun _ U => (∑ i ∈ U, v i)^2) (Ψ := fun _ => 1) continuous_const)
  have j₁ : Integrable (fun ω => (X (L ω) (U₀ ω))^2) μ := by simpa using i₁
  have j₂ : Integrable (fun ω => X (L ω) (U₀ ω)*(T ω-∑ i ∈ U₀ ω, v i)) μ :=
    i₂.congr (.of_forall fun ω => by simp only [Pi.sub_apply]; ring)
  have j₃ : Integrable (fun ω => (T ω-∑ i ∈ U₀ ω, v i)^2) μ :=
    i₃.congr (.of_forall fun ω => by simp only [Pi.sub_apply,Pi.add_apply]; ring)
  rw [← h.start' fun n U => (X n U)^2]
  have h₀ : 0 ≤ ∫ ω, (X (L ω) (U₀ ω))^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [← Real.sqrt_mul h₀]
  refine Real.abs_le_sqrt ?_
  have key (t : ℝ) : 0 ≤ (∫ ω, (X (L ω) (U₀ ω))^2 ∂μ)*(t*t)+
      (-2*∫ ω, X (L ω) (U₀ ω)*(T ω-∑ i ∈ U₀ ω, v i) ∂μ)*t+
        ∫ ω, (T ω-∑ i ∈ U₀ ω, v i)^2 ∂μ := by
    have h₁ : 0 ≤ ∫ ω, (t*X (L ω) (U₀ ω)-(T ω-∑ i ∈ U₀ ω, v i))^2 ∂μ :=
      integral_nonneg fun _ => sq_nonneg _
    have h₂ : (fun ω => (t*X (L ω) (U₀ ω)-(T ω-∑ i ∈ U₀ ω, v i))^2) = fun ω =>
        (t*t*(X (L ω) (U₀ ω))^2+(-2*t)*(X (L ω) (U₀ ω)*(T ω-∑ i ∈ U₀ ω, v i)))+
          (T ω-∑ i ∈ U₀ ω, v i)^2 := by funext ω; ring
    have h₃ := integral_add ((j₁.const_mul (t*t)).add (j₂.const_mul (-2*t))) j₃
    have h₄ := integral_add (j₁.const_mul (t*t)) (j₂.const_mul (-2*t))
    rw [integral_const_mul,integral_const_mul] at h₄
    rw [h₂] at h₁
    refine h₁.trans_eq (h₃.trans ?_)
    refine (congrArg (fun z => z+∫ ω, (T ω-∑ i ∈ U₀ ω, v i)^2 ∂μ) h₄).trans ?_
    ring
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

/-- (16.3) for a row, jointly with `L`: for `X = a_L+G_L(A)`,
`|E[X(T-V₀)]| ≤ C(√𝖯₁+(δ³𝖣₀)^{1/2}+√τ)‖X‖₂`. With `X` independent of `L` this is the
unconditional statement; in general it bounds the conditional projections averaged over `L`. -/
theorem row_projection {R₀ : ℝ} (hR₀ : 36 ≤ R₀) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
    ∀ {d m N : ℕ} [NeZero d] {v : Fin N → ℝ}, RowScores d m N v τ →
      ∀ f : Finset (Fin N) → ℝ, LeafTest v f →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → (∀ U, δ < |∑ i ∈ U, v i| → f U = thresholdTest v U) →
      ∀ P : ℝ, 0 ≤ P → LinearBound d m (fun U => f U-thresholdTest v U) P →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L : Ω → ℕ}
        {U₀ : Ω → Finset (Fin N)} {T : Ω → ℝ}, CutoffRead d m v (winR R₀ τ) f μ L U₀ T →
      ∀ (a : ℕ → ℝ) (g : ℕ → Fin N → ℝ), (∀ n, ∑ x, g n x = 0) →
      |∫ ω, affine a g (L ω) (U₀ ω)*(T ω-∑ i ∈ U₀ ω, v i) ∂μ| ≤
        C*(Real.sqrt P+Real.sqrt (δ^3*rowGap d m v f)+Real.sqrt τ)*
          Real.sqrt (cntMean d m fun n U => (affine a g n U)^2) := by
  obtain ⟨C₁,hC₁,k₁⟩ := linear_integral hR₀
  obtain ⟨t,ht,k₂⟩ := setup_winR hR₀
  set B := Real.sqrt (800000*Real.exp 36) with hB
  have hB₀ : 0 ≤ B := Real.sqrt_nonneg _
  refine ⟨30+C₁+B,by linarith,?_⟩
  filter_upwards [k₁,Ioo_mem_nhdsGT ht] with τ h₁ hτ d m N _ v h f hf δ hδ₀ hδ₁ hδ P hP₀ hP
    Ω _ μ L U₀ T hT a g hg
  have S := k₂ τ hτ.1 hτ.2 h
  have := h.nonempty
  have hτ₀ := h.pos
  obtain ⟨g₁,g₂⟩ := hf.diff
  have b₁ := h₁ h _ g₁ g₂ a g hg
  have b₂ := main_term h hf hδ₀ hδ₁ hδ hP₀ hP a hg
  have hsq := threshold_square S
  clear h₁ k₁ k₂
  generalize winR R₀ τ = R at *
  have hR : 0 ≤ R := by linarith [S.large]
  have h₂ := S.ok (s := R) (by rw [abs_of_nonneg hR])
  rw [abs_of_nonneg hR] at h₂
  have hH := cutoff_read h hR h₂ (threshold_shift v) (fun U _ => (threshold_bounds v U).1)
    fun U _ => (threshold_bounds v U).2
  have b₃ := hH.cauchy (affine a g)
  rw [hH.square h] at b₃
  have b₄ : Real.sqrt (R^2+setMean d m (fun U => (∑ i ∈ U, v i)^2)+
      ∫ s in (-R)..R, gain d m v s (thresholdTest v)) ≤ B*Real.sqrt τ := by
    rw [hB,← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hsq
  have ct (e : Finset (Fin N) → ℝ) : Continuous fun s => testMean d m v s (affine a g) e :=
    pathMean_continuous v _
  have e₁ : ∫ s in (-R)..R, testMean d m v s (affine a g) (fun U => f U-thresholdTest v U) =
      (∫ s in (-R)..R, testMean d m v s (affine a g) f)-
        ∫ s in (-R)..R, testMean d m v s (affine a g) (thresholdTest v) := by
    simp only [testMean_sub]
    exact intervalIntegral.integral_sub ((ct _).intervalIntegrable _ _)
      ((ct _).intervalIntegrable _ _)
  have m₁ := hT.mean (affine a g)
  have m₂ := hH.mean (affine a g)
  set A := Real.sqrt (cntMean d m fun n U => (affine a g n U)^2)
  have hA₀ : 0 ≤ A := Real.sqrt_nonneg _
  have b₅ := b₃.trans (mul_le_mul_of_nonneg_left b₄ hA₀)
  rw [m₂] at b₅
  rw [m₁]
  rw [e₁] at b₁
  have hs := Real.sqrt_nonneg P
  have hs₁ := Real.sqrt_nonneg (δ^3*rowGap d m v f)
  have hs₂ := Real.sqrt_nonneg τ
  generalize Real.sqrt P = p at *
  generalize Real.sqrt (δ^3*rowGap d m v f) = q at *
  generalize Real.sqrt τ = r at *
  have p₁ : 0 ≤ (C₁+B)*((p+q)*A) := by positivity
  have p₂ : 0 ≤ 30*(r*A) := by positivity
  have t₁ := abs_le.mp b₁; have t₂ := abs_le.mp b₂; have t₃ := abs_le.mp b₅
  rw [abs_le]; constructor <;> linarith

end
end WindowHomogeneous
