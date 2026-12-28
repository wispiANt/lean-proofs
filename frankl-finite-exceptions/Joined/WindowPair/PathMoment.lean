module

public import Joined.WindowPair.PathError

@[expose] public section

/-! 12.4(d) for the two rows of a pair, at random times with Gaussian tails. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge WindowHomogeneous
open scoped BigOperators Topology ENNReal

attribute [local instance] finsetMeasurable

/-- The constant of the fourth moment for Gaussian tails `Ce^{-cu²}`. -/
noncomputable def readConst (C c : ℝ) : ℝ :=
  let B₀ := (128*5160960)*Real.exp 1*(16:ℝ)^4*256
  let D := 161280*(10:ℝ)^8*Real.exp (7204*1)
  let E := 256*(B₀*(1+D)+D)
  16*(Real.sqrt (C*Real.exp c*E)*(720*(2/c)^6*Real.exp (2*c)/(1-Real.exp (-c/2))))

theorem readConst_nonneg {C c : ℝ} (hc : 0 < c) : 0 ≤ readConst C c := by
  unfold readConst
  have : Real.exp (-c/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have : 0 ≤ 1-Real.exp (-c/2) := by linarith
  positivity

theorem gauss_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → ℝ} (hS : Measurable S) {n : ℝ} (hn : ∀ x, |S x| ≤ n) {C c : ℝ} (hc : 0 < c)
    (h : ∫ x, Real.exp (c*S x^2) ∂μ ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x | t ≤ |S x|} ≤ C*Real.exp (-c*t^2) := by
  have hi : Integrable (fun x => Real.exp (c*S x^2)) μ :=
    Integrable.of_bound ((hS.pow_const 2).const_mul c).exp.aestronglyMeasurable (Real.exp (c*n^2))
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hc.le)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hn x) 2)
  have h₁ := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun x => (Real.exp_pos (c*S x^2)).le) hi (Real.exp (c*t^2))
  have h₂ : μ.real {x | t ≤ |S x|} ≤ μ.real {x | Real.exp (c*t^2) ≤ Real.exp (c*S x^2)} :=
    measureReal_mono fun x hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by
      rw [← sq_abs (S x)]; exact pow_le_pow_left₀ ht hx 2) hc.le)
  have h₃ : Real.exp (-c*t^2)*Real.exp (c*t^2) = 1 := by rw [← Real.exp_add]; simp
  have h₄ := (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (c*t^2)).le).trans (h₁.trans h)
  calc μ.real {x | t ≤ |S x|} = Real.exp (-c*t^2)*(Real.exp (c*t^2)*μ.real {x | t ≤ |S x|}) := by
        rw [← mul_assoc,h₃,one_mul]
    _ ≤ Real.exp (-c*t^2)*C := mul_le_mul_of_nonneg_left h₄ (Real.exp_pos _).le
    _ = _ := mul_comm _ _

variable {d k N n : ℕ} [NeZero d] {τ R : ℝ} {v : Fin N → ℝ}

theorem middle_fourth (hs : RowSetup d (d+k) N v τ R)
    (h : PairWindow d k N v 10 τ (rowRate d) R (n:ℝ)) {S Z : Trial d k N (rowRate d) → ℝ}
    (mS : Measurable S) (mZ : Measurable Z) (bS : ∀ ω, |S ω| ≤ n) (bZ : ∀ ω, |Z ω| ≤ n)
    {C c : ℝ} (hc : 0 < c)
    (gS : ∫ ω, Real.exp (c*S ω^2) ∂trialLaw d k v 10 (rowRate d) (n:ℝ) ≤ C)
    (gZ : ∫ ω, Real.exp (c*Z ω^2) ∂trialLaw d k v 10 (rowRate d) (n:ℝ) ≤ C) :
    ∫⁻ ω, ENNReal.ofReal (|continuousMiddleRowError v ω.1 (S ω) (Z ω)|^4)
      ∂trialLaw d k v 10 (rowRate d) (n:ℝ) ≤ ENNReal.ofReal (readConst C c*τ^2) := by
  have := h.prob
  have := h.probState
  have := h.orders
  have hC : 0 ≤ C := (integral_nonneg fun _ => (Real.exp_pos _).le).trans gS
  have hne₁ : Nonempty (PoolPositions d (Fin 0) (Fin 0 ⊕ (Fin d ⊕ Fin k)) ≃ Fin N) :=
    ⟨(mergeABOrder d (Fin 0) (Fin 0) (Fin k)).trans (Classical.arbitrary _)⟩
  have hne₂ : Nonempty (PoolPositions d (Fin 0) (Fin k ⊕ (Fin d ⊕ Fin 0)) ≃ Fin N) :=
    ⟨(mergeBOOrder d (Fin 0) (Fin 0) (Fin k)).trans (Classical.arbitrary _)⟩
  have hS := hs.scores
  have hd : (0:ℝ) < d := by exact_mod_cast h.d0
  have hτ := h.τ0
  have hτ₁ := hs.small
  have e₁ : (d:ℝ)/rowRate d = 10 := by unfold rowRate; field_simp
  have hF : 5*⌊rowRate d+rowRate d⌋₊ ≤ d := by
    have : ((⌊rowRate d+rowRate d⌋₊:ℕ):ℝ) ≤ rowRate d+rowRate d :=
      Nat.floor_le (by unfold rowRate; positivity)
    have h₁ : 5*((⌊rowRate d+rowRate d⌋₊:ℕ):ℝ) ≤ d := by unfold rowRate at this ⊢; linarith
    exact_mod_cast h₁
  have hF' : 5*((⌊rowRate d+rowRate d⌋₊:ℕ):ℝ) ≤ d := by exact_mod_cast hF
  have hcard := h.card
  have hlarge := hS.large
  have hinv := hS.inv_le
  have hdτ : 6 ≤ (d:ℝ)*τ := by nlinarith
  have hvar : rowRate d ≤ 2*1*(d:ℝ)^2*τ^2 := by unfold rowRate; nlinarith
  have hclip := h.clip
  have hT (X : Trial d k N (rowRate d) → ℝ) (mX : Measurable X) (bX : ∀ ω, |X ω| ≤ n)
      (gX : ∫ ω, Real.exp (c*X ω^2) ∂trialLaw d k v 10 (rowRate d) (n:ℝ) ≤ C) :
      ∀ t ≥ (0:ℝ), trialLaw d k v 10 (rowRate d) (n:ℝ) {ω | t ≤ |X ω|} ≤
        ENNReal.ofReal (C*Real.exp (-c*t^2)) := fun t ht => by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (gauss_tail mX bX hc gX ht)
  have hp : MeasurePreserving (Prod.fst : Trial d k N (rowRate d) → PState d k N (rowRate d))
      (trialLaw d k v 10 (rowRate d) (n:ℝ))
      (continuousResetMergeLaw v ((d:ℝ)/rowRate d) (rowRate d) (n:ℝ)) := by
    rw [e₁]; exact measurePreserving_fst
  have key := continuous_reset_merge_gaussian_read (trialLaw d k v 10 (rowRate d) (n:ℝ)) v 1 (d:ℝ) τ
    (rowRate d) hd rowRate_pos hτ (by linarith) hS.bd hS.norm hS.sum ((N+1)/2) rowRate_floor.le
    (by omega) (by omega) (by omega) (by rw [div_le_one hd]; linarith) hdτ hvar n
    (by rw [e₁]; linarith) (by rw [e₁]; linarith) Prod.fst hp S Z mS mZ bS bZ C c hC hc
    (hT S mS bS gS) (hT Z mZ bZ gZ)
  refine key.trans (le_of_eq ?_)
  have hq : 0 ≤ 1-Real.exp (-c/2) := by
    have : Real.exp (-c/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  rw [e₁,← ENNReal.ofReal_add (by positivity) (by positivity),
    show (8:ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  unfold readConst
  ring

/-- 12.4(d) for the middle row at the random times `(S,Z)`. -/
theorem scoreB_fourth (hs : RowSetup d (d+k) N v τ R)
    (h : PairWindow d k N v 10 τ (rowRate d) R (n:ℝ)) {S Z : Trial d k N (rowRate d) → ℝ}
    (mS : Measurable S) (mZ : Measurable Z) (bS : ∀ ω, |S ω| ≤ n) (bZ : ∀ ω, |Z ω| ≤ n)
    {C c : ℝ} (hc : 0 < c)
    (gS : ∫ ω, Real.exp (c*S ω^2) ∂trialLaw d k v 10 (rowRate d) (n:ℝ) ≤ C)
    (gZ : ∫ ω, Real.exp (c*Z ω^2) ∂trialLaw d k v 10 (rowRate d) (n:ℝ) ≤ C) :
    ∫ ω, (setScore v (stateB ω.1 (S ω) (Z ω))-setScore v (stateB ω.1 0 0)-S ω+Z ω)^4
      ∂trialLaw d k v 10 (rowRate d) (n:ℝ) ≤ readConst C c*τ^2 := by
  have hgood := measurePreserving_fst (μ := continuousResetMergeLaw (K := d) (A := Fin 0)
    (B := Fin 0) (O := Fin k) v 10 (rowRate d) (n:ℝ)) (ν := coinLaw.prod coinLaw)
      |>.quasiMeasurePreserving.ae (state_good h.κ0.le h.u0.le h.hv h.clip)
  have mF : Measurable fun ω : Trial d k N (rowRate d) => (setScore v (stateB ω.1 (S ω) (Z ω))-
      setScore v (stateB ω.1 0 0)-S ω+Z ω)^4 :=
    ((((((setScore_measurable v).comp (stateB_measurable measurable_fst mS mZ)).sub
      ((setScore_measurable v).comp (stateB_measurable measurable_fst measurable_const
        measurable_const))).sub mS).add mZ).pow_const 4)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => by positivity)
    mF.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (readConst_nonneg hc) (sq_nonneg _)) ?_
  refine (lintegral_mono_ae ?_).trans (middle_fourth hs h mS mZ bS bZ hc gS gZ)
  filter_upwards [hgood] with ω hω
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have := StateGood.scoreB hω (bS ω) (bZ ω)
  rw [this,Even.pow_abs (by decide)]
  congr 1; ring

/-- 12.4(d) for the row `A` at the random time `S`. -/
theorem scoreA_fourth (hs : RowSetup d (d+k) N v τ R)
    (h : PairWindow d k N v 10 τ (rowRate d) R (n:ℝ)) {S : Trial d k N (rowRate d) → ℝ}
    (mS : Measurable S) (bS : ∀ ω, |S ω| ≤ n) {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c)
    (gS : ∫ ω, Real.exp (c*S ω^2) ∂trialLaw d k v 10 (rowRate d) (n:ℝ) ≤ C) :
    ∫ ω, (setScore v (stateA ω.1 (S ω))-setScore v (stateA ω.1 0)+S ω)^4
      ∂trialLaw d k v 10 (rowRate d) (n:ℝ) ≤ readConst C c*τ^2 := by
  have := h.prob
  have b₀ : ∀ _ : Trial d k N (rowRate d), |(0:ℝ)| ≤ n := fun _ => by rw [abs_zero]; exact h.u0.le
  have hgood := measurePreserving_fst (μ := continuousResetMergeLaw (K := d) (A := Fin 0)
    (B := Fin 0) (O := Fin k) v 10 (rowRate d) (n:ℝ)) (ν := coinLaw.prod coinLaw)
      |>.quasiMeasurePreserving.ae (state_good h.κ0.le h.u0.le h.hv h.clip)
  have mF : Measurable fun ω : Trial d k N (rowRate d) => (setScore v (stateA ω.1 (S ω))-
      setScore v (stateA ω.1 0)+S ω)^4 :=
    (((((setScore_measurable v).comp (stateA_measurable measurable_fst mS)).sub
      ((setScore_measurable v).comp (stateA_measurable measurable_fst
        measurable_const))).add mS).pow_const 4)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => by positivity)
    mF.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (readConst_nonneg hc) (sq_nonneg _)) ?_
  refine (lintegral_mono_ae ?_).trans (middle_fourth hs h mS (Z := fun _ => 0) measurable_const bS b₀
    hc gS (by simpa using hC))
  filter_upwards [hgood] with ω hω
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have := StateGood.scoreA hω (bS ω)
  rw [this,Even.pow_abs (by decide)]
  ring
end WindowPair
