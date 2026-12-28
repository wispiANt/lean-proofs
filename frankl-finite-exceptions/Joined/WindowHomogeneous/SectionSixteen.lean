module

public import Joined.WindowHomogeneous.LeafRow

@[expose] public section

/-! (16.2) and (16.3) for the leaf test of a homogeneous sequence, for every cutoff `T` on the
space of `V₀`. -/

namespace WindowHomogeneous

open Filter Finset Window Window.Location WindowMerge MeasureTheory
open scoped BigOperators Topology

/-- `T` is the cutoff of the leaf test at index `i`, on the space of `L` and `A`. -/
def LeafRead (s : HomogeneousSequence) (η δ : ℝ) (i : ℕ) [NeZero (s.d i)] {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (L : Ω → ℕ) (U₀ : Ω → Finset (Fin (s.N i)))
    (T : Ω → ℝ) : Prop :=
  CutoffRead (s.d i) (s.N i-2*s.d i) (s.coeff i) (winR 36 (s.tau i)) (leafRow s η δ i) μ L U₀ T

theorem tau_within {s : HomogeneousSequence} {ε : ℝ} (hs : s.Valid ε) :
    Tendsto s.tau atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨hs.2.2.2.1,(eventually_good hs).mono fun _ h => tau_pos h⟩

theorem eventually_scores {s : HomogeneousSequence} {ε : ℝ} (hs : s.Valid ε) :
    ∀ᶠ i in atTop, Good s i ∧
      RowScores (s.d i) (s.N i-2*s.d i) (s.N i) (s.coeff i) (s.tau i) := by
  filter_upwards [eventually_good hs,hs.2.1.eventually_ge_atTop 6,
    hs.2.2.2.1.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with i h hd hτ
  exact ⟨h,rowScores_of_good h hd (by linarith)⟩

/-- The cutoff exists. -/
theorem leaf_read {s : HomogeneousSequence} {ε : ℝ} (hs : s.Valid ε) {η δ : ℝ} (hη : 0 < η)
    (hηδ : η ≤ δ) (hδ : δ ≤ 1) : ∀ᶠ i in atTop, ∀ [NeZero (s.d i)],
      LeafRead s η δ i (pathLaw (s.d i) (s.N i-2*s.d i) (s.N i)) (fun ω => ω.1.1)
        (fun ω => referencePool ω.1.2) (cutoffOf (s.coeff i) (leafRow s η δ i)
          (winR 36 (s.tau i))) := by
  obtain ⟨t,ht,k⟩ := setup_winR (R₀ := 36) le_rfl
  filter_upwards [eventually_scores hs,(tau_within hs).eventually (Ioo_mem_nhdsGT ht)]
    with i hi hτ _
  have S := k _ hτ.1 hτ.2 hi.2
  have hR : 0 ≤ winR 36 (s.tau i) := by linarith [S.large]
  have h₂ := S.ok (s := winR 36 (s.tau i)) (by rw [abs_of_nonneg hR])
  rw [abs_of_nonneg hR] at h₂
  have hf := leafRow_test hi.1 hη hηδ hδ
  exact cutoff_read hi.2 hR h₂ (leafRow_shift hi.1) (fun U _ => hf.low U) fun U _ => hf.high U

/-- `ET` is the mean cutoff of (16.1). -/
theorem leaf_mean {s : HomogeneousSequence} {ε : ℝ} (hs : s.Valid ε) (η δ : ℝ) :
    ∀ᶠ i in atTop, ∀ [NeZero (s.d i)] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      {L : Ω → ℕ} {U₀ : Ω → Finset (Fin (s.N i))} {T : Ω → ℝ}, LeafRead s η δ i μ L U₀ T →
      ∫ ω, T ω ∂μ = leafCutoff s η δ i := by
  filter_upwards [eventually_scores hs] with i hi _ Ω _ μ L U₀ T hT
  have := hi.2.nonempty
  have h₁ := hT.moment (fun _ _ => 1) (Ψ := fun s => s) (ψ := fun _ => 1) hasDerivAt_id
    continuous_const
  rw [hT.start' fun _ _ => 1,cntMean_one fun _ => (1:ℝ),setMean_const] at h₁
  simp only [one_mul,mul_one] at h₁
  rw [h₁]
  refine Eq.trans ?_ (cutoffMean_congr (d := s.d i) (m := s.N i-2*s.d i) (s.coeff i)
    (winR 36 (s.tau i)) (f := leafRow s η δ i) fun U hU => leafRow_eq hU)
  unfold cutoffMean
  congr 2; funext t
  rw [← testMean_one]; unfold testMean; simp only [one_mul]

theorem error_tendsto {s : HomogeneousSequence} {ε : ℝ} (hs : s.Valid ε) {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ i in atTop, ∀ [NeZero (s.d i)],
      root (s.d i) (s.N i-2*s.d i)
        (fun U => leafRow s η δ i U-thresholdTest (s.coeff i) U) ≤ κ := by
  filter_upwards [eventually_scores hs,
    hs.2.2.2.2.eventually (gt_mem_nhds (by positivity : (0:ℝ) < κ^4))] with i hi hdis _
  have := hi.2.nonempty
  have h₁ : setMean (s.d i) (s.N i-2*s.d i)
      (fun U => (leafRow s η δ i U-thresholdTest (s.coeff i) U)^2) ≤ κ^4 := by
    rw [average_row (s := s) (i := i) _ (fun X => (leaf s η δ i X-s.threshold i X)^2)
      fun U hU => by rw [leafRow_eq hU]; rfl]
    refine le_trans (avg_mono fun X hX => ?_) hdis.le
    refine le_trans ?_ (leaf_sub_le hη hδ X)
    have h₂ := leaf_error_le (η := η) (δ := δ) hi.1 hX
    rw [← sq_abs] at h₂ ⊢
    have h₃ : |leaf s η δ i X-s.threshold i X| ≤ 1 := by
      by_contra h₄; nlinarith [not_le.mp h₄]
    nlinarith [abs_nonneg (leaf s η δ i X-s.threshold i X)]
  unfold root
  refine Real.sqrt_le_iff.mpr ⟨hκ.le,Real.sqrt_le_iff.mpr ⟨by positivity,h₁.trans_eq ?_⟩⟩
  ring

/-- `2c_σ ≥ 4` once `r ≥ 3`. -/
theorem two_le_const {d m N : ℕ} [NeZero d] {v : Fin N → ℝ} {τ : ℝ} (h : RowScores d m N v τ)
    (hN : 3*d ≤ N) : 2 ≤ rowConst d N := by
  obtain ⟨-,-,r₃,-⟩ := rowSigma_facts h
  have hN₀ : (0:ℝ) < N := by exact_mod_cast (by have := h.large; omega : 0 < N)
  have hN₁ : 3*(d:ℝ) ≤ N := by exact_mod_cast hN
  have h₁ : 2/3 ≤ (rowSigma d N)^2 := by rw [r₃,le_div_iff₀ hN₀]; linarith
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [Real.pi_gt_three]

/-- **(16.2).** `4𝖣₀-o(ξ) ≤ E(T-V₀)² ≤ C(𝖣₀+τ)`. The printed constant `2c_σ` is at least `4`. -/
theorem leaf_square : ∃ C : ℝ, 1 ≤ C ∧ ∀ {s : HomogeneousSequence} {ε : ℝ}, s.Valid ε →
    ∀ {η δ : ℝ}, 0 < η → η ≤ δ → δ ≤ 1 → ∀ κ : ℝ, 0 < κ → ∀ᶠ i in atTop,
      ∀ [NeZero (s.d i)] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L : Ω → ℕ}
        {U₀ : Ω → Finset (Fin (s.N i))} {T : Ω → ℝ}, LeafRead s η δ i μ L U₀ T →
      4*leafDiscrepancy s η δ i-κ*s.tau i ≤ ∫ ω, (T ω-∑ x ∈ U₀ ω, s.coeff i x)^2 ∂μ ∧
        ∫ ω, (T ω-∑ x ∈ U₀ ω, s.coeff i x)^2 ∂μ ≤ C*(leafDiscrepancy s η δ i+s.tau i) := by
  obtain ⟨C,hC,k⟩ := row_square (R₀ := 36) le_rfl
  refine ⟨18+C,by linarith,?_⟩
  intro s ε hs η δ hη hηδ hδ κ hκ
  have hκ' : 0 < κ/(2*C) := by positivity
  filter_upwards [eventually_scores hs,(tau_within hs).eventually k,
    error_tendsto hs hη (hη.trans_le hηδ) hκ',hs.2.2.2.1.eventually (gt_mem_nhds hκ'),
    hs.1.eventually_ge_atTop 3] with i hi hk hρ hτ hr _ Ω _ μ L U₀ T hT
  have := hi.2.nonempty
  obtain ⟨h₁,h₂⟩ := hk hi.2 _ (leafRow_test hi.1 hη hηδ hδ) hT
  rw [rowGap_leaf] at h₁ h₂
  have hD : 0 ≤ leafDiscrepancy s η δ i := leafDiscrepancy_nonneg
  have hc := (rowConst_le hi.2).2
  have hc₁ := two_le_const hi.2 (Nat.mul_le_mul_right _ hr : 3*s.d i ≤ s.r i*s.d i)
  have hτ₀ := hi.2.pos
  have h₃ : C*s.tau i*(root (s.d i) (s.N i-2*s.d i)
      (fun U => leafRow s η δ i U-thresholdTest (s.coeff i) U)+s.tau i) ≤ κ*s.tau i := by
    refine (mul_le_mul_of_nonneg_left (add_le_add hρ hτ.le) (by positivity)).trans
      (le_of_eq ?_)
    field_simp; ring
  constructor <;> nlinarith

/-- **(16.3)**, jointly with `L`. `X = a_L+G_L(A)` with `ΣG_n = 0` is an arbitrary linear
statistic for each value of `L`. -/
theorem leaf_projection : ∃ C : ℝ, 1 ≤ C ∧ ∀ {s : HomogeneousSequence} {ε : ℝ}, s.Valid ε →
    ∀ {η δ : ℝ}, 0 < η → η ≤ δ → δ ≤ 1 → ∀ᶠ i in atTop,
      ∀ [NeZero (s.d i)] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L : Ω → ℕ}
        {U₀ : Ω → Finset (Fin (s.N i))} {T : Ω → ℝ}, LeafRead s η δ i μ L U₀ T →
      ∀ (a : ℕ → ℝ) (g : ℕ → Fin (s.N i) → ℝ), (∀ n, ∑ x, g n x = 0) →
      (∫ ω, affine a g (L ω) (U₀ ω)*(T ω-∑ x ∈ U₀ ω, s.coeff i x) ∂μ)^2 ≤
        C*(leafProjection s η δ i+δ^3*leafDiscrepancy s η δ i+s.tau i)*
          ∫ ω, (affine a g (L ω) (U₀ ω))^2 ∂μ := by
  obtain ⟨C,hC,k⟩ := row_projection (R₀ := 36) le_rfl
  refine ⟨3*C^2,by nlinarith,?_⟩
  intro s ε hs η δ hη hηδ hδ
  have hδ₀ := hη.trans_le hηδ
  filter_upwards [eventually_scores hs,(tau_within hs).eventually k]
    with i hi hk _ Ω _ μ L U₀ T hT a g hg
  have := hi.2.nonempty
  have h₁ := hk hi.2 _ (leafRow_test hi.1 hη hηδ hδ) δ hδ₀.le hδ
    (fun U hU => leafRow_off hη hηδ U hU) _ leafProjection_nonneg (leaf_linearBound hi.1) hT a g hg
  rw [rowGap_leaf] at h₁
  rw [hT.start' fun n U => (affine a g n U)^2]
  have hA : 0 ≤ cntMean (s.d i) (s.N i-2*s.d i) fun n U => (affine a g n U)^2 :=
    cntMean_nonneg fun _ _ => sq_nonneg _
  have hD : 0 ≤ leafDiscrepancy s η δ i := leafDiscrepancy_nonneg
  have hP : 0 ≤ leafProjection s η δ i := leafProjection_nonneg
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hA] at h₂
  refine h₂.trans (mul_le_mul_of_nonneg_right ?_ hA)
  have e₁ := Real.sq_sqrt hP
  have e₂ := Real.sq_sqrt (by positivity : 0 ≤ δ^3*leafDiscrepancy s η δ i)
  have e₃ := Real.sq_sqrt hi.2.pos.le
  generalize Real.sqrt (leafProjection s η δ i) = p at *
  generalize Real.sqrt (δ^3*leafDiscrepancy s η δ i) = q at *
  generalize Real.sqrt (s.tau i) = r at *
  rw [← e₁,← e₂,← e₃,mul_comm (3:ℝ),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
  nlinarith [sq_nonneg (p-q),sq_nonneg (p-r),sq_nonneg (q-r)]

end WindowHomogeneous
