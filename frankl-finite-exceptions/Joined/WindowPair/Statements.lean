module

public import Joined.WindowPair.Final

@[expose] public section

/-! The statements of §17 for the leaf rows of a homogeneous sequence: Lemma 17.2, (17.1), the
claim, and Proposition 17.1 together with (16.1) for the same pair. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge WindowHomogeneous Filter Window Window.Location
open scoped BigOperators Topology

attribute [local instance] finsetMeasurable

/-- The law of the pair of rows at index `i`. -/
noncomputable def leafLaw (s : HomogeneousSequence) (i : ℕ) :
    Measure (Trial (s.d i) (s.N i-3*s.d i) (s.N i) (rowRate (s.d i))) :=
  trialLaw (s.d i) (s.N i-3*s.d i) (s.coeff i) 10 (rowRate (s.d i)) (⌈2*winR 36 (s.tau i)⌉₊:ℝ)

/-- `ET` for the row `A` of the pair. -/
noncomputable def leafTime (s : HomogeneousSequence) (η δ : ℝ) (i : ℕ) : ℝ :=
  ∫ ω, cutA (winR 36 (s.tau i)) (leafRow s η δ i) ω ∂leafLaw s i

/-- The law is a probability measure for all large `i`, so that `leafGain` is the gain. -/
theorem pair_law (s : HomogeneousSequence) (ε : ℝ) (hs : s.Valid ε) :
    ∀ᶠ i in atTop, IsProbabilityMeasure (leafLaw s i) := by
  filter_upwards [eventually_rows hs one_pos le_rfl le_rfl,eventually_scores hs] with i h₁ hi
  haveI : NeZero (s.d i) := ⟨by have := hi.1.d_pos; omega⟩
  exact h₁.1.prob

theorem cut_facts {δ : ℝ} (hδ : 0 < δ) {q : ℕ} (hq : 1 ≤ q) : 0 < cut δ q ∧ cut δ q ≤ δ := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  exact ⟨by unfold cut; positivity,div_le_self hδ.le (by linarith)⟩

/-- **Lemma 17.2.** -/
theorem pair_lemma : ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ q : ℕ, 1 ≤ q →
    ∀ (s : HomogeneousSequence) (ε : ℝ), s.Valid ε → ∀ κ : ℝ, 0 < κ → ∀ᶠ i in atTop,
      let R := winR 36 (s.tau i)
      let f := leafRow s (cut δ q) δ i
      let v := s.coeff i
      let H := ∫ ω, trialZ R f v ω^2 ∂leafLaw s i
      let p := leafProjection s (cut δ q) δ i+δ^3*leafDiscrepancy s (cut δ q) δ i+s.tau i
      |∫ ω, trialZ R f v ω*trialZB R f v ω 0 ∂leafLaw s i| ≤ κ*H+C*p ∧
      ∀ ψ : UData (s.N i) (rowRate (s.d i)) R → ℝ, Measurable ψ → (∃ D, ∀ y, |ψ y| ≤ D) →
        |∫ ω, trialZ R f v ω*ψ (trialU R ω) ∂leafLaw s i| ≤
          ((1/2+κ)*Real.sqrt H+C*Real.sqrt p)*Real.sqrt (∫ ω, ψ (trialU R ω)^2 ∂leafLaw s i) := by
  obtain ⟨C₃,hC₃,k₃⟩ := leaf_projection
  refine ⟨C₃,by linarith,fun δ hδ hδ₁ q hq s ε hs κ hκ => ?_⟩
  obtain ⟨hη,hηδ⟩ := cut_facts hδ hq
  filter_upwards [eventually_rows hs hη hηδ hδ₁,k₃ hs hη hηδ hδ₁,eventually_scores hs,
    eventually_loss hs hκ] with i h₁ h₃ hi hl
  haveI : NeZero (s.d i) := ⟨by have := hi.1.d_pos; omega⟩
  obtain ⟨h,e,-⟩ := h₁
  intro R f v H p
  have hread : LeafRead s (cut δ q) δ i (pairLaw (s.d i) (s.N i-3*s.d i) ⌈2*winR 36 (s.tau i)⌉₊
      (s.coeff i)) (fun ω => ω.1.1.1.val) (fun ω => stateA ω.1 0) (cutA R f) := by
    unfold LeafRead; rw [e]; exact h.read
  have hp : 0 ≤ p := by
    have := WindowPair.leafProjection_nonneg s (cut δ q) δ i
    have : 0 ≤ leafDiscrepancy s (cut δ q) δ i := leafDiscrepancy_nonneg
    have := h.win.τ0
    positivity
  have hQ := linear_counts (f := f) h.win (Q := C₃*p) (by positivity) (h₃ hread)
  have hH : 0 ≤ H := integral_nonneg fun _ => sq_nonneg _
  have hc : Real.sqrt (C₃*p) ≤ C₃*Real.sqrt p := by
    rw [Real.sqrt_mul (by linarith)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)
      (Real.sqrt_nonneg _)
  constructor
  · exact (pair_covariance h.win hQ).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right hl.1 hH) _)
  · rintro ψ hψ ⟨D,hD⟩
    refine (pair_projection h.win hQ hψ hD).trans (mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_right hl.2 (Real.sqrt_nonneg _)) hc) (Real.sqrt_nonneg _))

/-- **(17.1) and the claim.** The score of the union is the sum of the scores of the two rows. -/
theorem pair_claim : ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ q : ℕ, 1 ≤ q →
    ∀ (s : HomogeneousSequence) (ε : ℝ), s.Valid ε → ∀ᶠ i in atTop,
      let R := winR 36 (s.tau i)
      let f := leafRow s (cut δ q) δ i
      let v := s.coeff i
      let H := ∫ ω, trialZ R f v ω^2 ∂leafLaw s i
      (∫ ω, (trialSum R f ω-setScore v (stateU ω.1 0)-trialZ R f v ω-
        trialZB R f v ω (cutA R f ω))^2 ∂leafLaw s i) ≤ C*s.tau i ∧
      |(∫ ω, trialZB R f v ω (cutA R f ω)^2 ∂leafLaw s i)-H| ≤ C*s.tau i ∧
      |(∫ ω, trialZ R f v ω*trialZB R f v ω (cutA R f ω) ∂leafLaw s i)-
        ∫ ω, trialZ R f v ω*trialZB R f v ω 0 ∂leafLaw s i| ≤
          C*(s.tau i+Real.sqrt (s.tau i*H)) := by
  obtain ⟨c₁,c₂,c₃,-,-,c₆⟩ := stepK_large le_rfl
  refine ⟨stepK 1,by linarith,fun δ hδ hδ₁ q hq s ε hs => ?_⟩
  obtain ⟨hη,hηδ⟩ := cut_facts hδ hq
  filter_upwards [eventually_rows hs hη hηδ hδ₁,eventually_scores hs] with i h₁ hi
  haveI : NeZero (s.d i) := ⟨by have := hi.1.d_pos; omega⟩
  obtain ⟨h,-⟩ := h₁
  have hτ := h.win.τ0.le
  exact ⟨h.split.trans (mul_le_mul_of_nonneg_right c₁ hτ),
    h.claim_sq'.trans (mul_le_mul_of_nonneg_right c₂ hτ),
    h.claim_cross.trans (mul_le_mul_of_nonneg_right c₃ (by positivity))⟩

/-- **Proposition 17.1** and (16.1) for the same pair of rows: `RowMean` for the mean cutoff `ET` of
the row `A`, and `PairGain` for the mean gain of two trials of the pair. -/
theorem pair_inputs : ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ δ₀ ≤ 1/10 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∀ q : ℕ, 1 ≤ q → ∀ (s : HomogeneousSequence) (ε : ℝ), s.Valid ε →
      (∀ i, 0 ≤ leafGain s (cut δ q) δ i) ∧ RowMean C δ q s (leafTime s (cut δ q) δ) ∧
        PairGain C δ q s (leafGain s (cut δ q) δ) := by
  obtain ⟨C,δ₀,hC,hδ₀,hδ₁,h⟩ := pair_gain
  refine ⟨C+6,δ₀,by linarith,hδ₀,hδ₁,fun δ hδ hδ' q hq s ε hs =>
    ⟨fun i => leafGain_nonneg _ _ _ i,fun κ hκ => ?_,fun κ hκ => ?_⟩⟩
  · obtain ⟨hη,hηδ⟩ := cut_facts hδ hq
    filter_upwards [rowMean_leafCutoff hs hδ (by linarith) (by omega : 0 < q) κ hκ,
      pair_mean hs hη hηδ (by linarith)] with i h₁ h₂
    have h₃ : leafTime s (cut δ q) δ i = leafCutoff s (cut δ q) δ i := h₂
    rw [h₃]
    have hD : 0 ≤ leafDiscrepancy s (cut δ q) δ i := leafDiscrepancy_nonneg
    refine h₁.trans (add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hδ.le) hD) _)
  · filter_upwards [h δ hδ hδ' q hq s ε hs κ hκ] with i h₁
    refine h₁.trans (add_le_add_left (mul_le_mul_of_nonneg_right (by linarith) ?_) _)
    have := WindowPair.leafProjection_nonneg s (cut δ q) δ i
    have := tau_nonneg s i
    have := mul_nonneg hδ.le (leafGain_nonneg s (cut δ q) δ i)
    linarith
end WindowPair
