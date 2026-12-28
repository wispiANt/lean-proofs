module

public import Joined.WindowPair.ClaimUse

@[expose] public section

/-! The claim of 17.1 for the cross term `EZZ^T`. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge WindowHomogeneous Filter
open scoped BigOperators Topology

attribute [local instance] finsetMeasurable

variable {d k N n : ℕ} [NeZero d] {v : Fin N → ℝ} {τ R : ℝ} {f : Finset (Fin N) → ℝ}

/-- `Z+V_A(T)`, the path error of `A` at `T`. -/
noncomputable def pathErrA (R : ℝ) (f : Finset (Fin N) → ℝ) (v : Fin N → ℝ)
    (ω : Trial d k N (rowRate d)) : ℝ := setScore v (stateA ω.1 (cutA R f ω))-setScore v (stateA ω.1 0)+cutA R f ω

theorem sq_of_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (mX : Measurable X) {B : ℝ} (hB : ∀ ω, |X ω| ≤ B) {K τ : ℝ} (hK : 0 ≤ K)
    (hτ : 0 < τ) (h : ∫ ω, X ω^4 ∂μ ≤ K*τ^2) : ∫ ω, X ω^2 ∂μ ≤ (K+1)*τ := by
  have i (j : ℕ) : Integrable (fun ω => X ω^j) μ :=
    integrable_of_abs_le (B := B^j) (mX.pow_const j) fun ω => by
      change |X ω^j| ≤ _; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB ω) j
  have h₁ : ∫ ω, X ω^2 ∂μ ≤ ∫ ω, (1/τ*X ω^4+τ) ∂μ := by
    refine integral_mono (i 2) (((i 4).const_mul _).add (integrable_const _)) fun ω => ?_
    change X ω^2 ≤ 1/τ*X ω^4+τ
    have h₂ : 1/τ*X ω^4+τ-X ω^2 = 1/τ*((X ω^2-τ/2)^2+3/4*τ^2) := by field_simp; ring
    have : 0 ≤ 1/τ*((X ω^2-τ/2)^2+3/4*τ^2) := by positivity
    linarith
  rw [integral_add ((i 4).const_mul _) (integrable_const _),integral_const_mul] at h₁
  simp only [integral_const,probReal_univ,one_smul] at h₁
  have h₃ : 1/τ*∫ ω, X ω^4 ∂μ ≤ 1/τ*(K*τ^2) := mul_le_mul_of_nonneg_left h (by positivity)
  have h₄ : 1/τ*(K*τ^2) = K*τ := by field_simp
  linarith

theorem cauchy_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (mX : Measurable X) (mY : Measurable Y) {B : ℝ} (bX : ∀ ω, |X ω| ≤ B)
    (bY : ∀ ω, |Y ω| ≤ B) :
    |∫ ω, X ω*Y ω ∂μ| ≤ Real.sqrt (∫ ω, X ω^2 ∂μ)*Real.sqrt (∫ ω, Y ω^2 ∂μ) := by
  have i {X : Ω → ℝ} (mX : Measurable X) (bX : ∀ ω, |X ω| ≤ B) : Integrable (fun ω => X ω^2) μ :=
    integrable_of_abs_le (B := B^2) (mX.pow_const 2) fun ω => by
      change |X ω^2| ≤ _; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bX ω) 2
  have h₁ : Integrable (fun ω => X ω*Y ω) μ := by
    refine integrable_of_abs_le (B := B*B) (mX.mul mY) fun ω => ?_
    change |X ω*Y ω| ≤ _
    rw [abs_mul]; exact mul_le_mul (bX ω) (bY ω) (abs_nonneg _) ((abs_nonneg _).trans (bX ω))
  rw [← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
  refine Real.abs_le_sqrt ?_
  have hd := discrim_le_zero (a := ∫ ω, X ω^2 ∂μ) (b := 2*∫ ω, X ω*Y ω ∂μ) (c := ∫ ω, Y ω^2 ∂μ)
    fun t => by
      have h₂ : 0 ≤ ∫ ω, (t*X ω+Y ω)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      have e : (∫ ω, (t*X ω+Y ω)^2 ∂μ) = ∫ ω, (t^2*X ω^2+2*t*(X ω*Y ω)+Y ω^2) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun ω => by ring)
      have i₁ : Integrable (fun ω => t^2*X ω^2+2*t*(X ω*Y ω)) μ :=
        ((i mX bX).const_mul _).add (h₁.const_mul _)
      rw [e,integral_add i₁ (i mY bY),integral_add ((i mX bX).const_mul _) (h₁.const_mul _),
        integral_const_mul,integral_const_mul] at h₂
      linarith
  unfold discrim at hd
  linarith

variable (h : PairRows d k N n v τ R f)
include h

/-- `Z^s` as a relative function. -/
theorem PairRows.zb_bound (a b : ℝ) (ha : |a| ≤ R) (hb : |b| ≤ N*τ) :
    |(fun p : ℝ × ℝ => p.1-p.2) (a,b)| ≤ R+N*τ := (abs_sub _ _).trans (add_le_add ha hb)

theorem PairRows.mZT : Measurable fun ω : Trial d k N (rowRate d) => trialZB R f v ω (cutA R f ω) :=
  trialZB_measurable h.R1.le h.mT

theorem PairRows.bZB (s : ℝ) (ω : Trial d k N (rowRate d)) : |trialZB R f v ω s| ≤ R+N*τ :=
  trialZB_le h.R1.le h.win.hv h.win.τ0.le ω s

theorem PairRows.bZ (ω : Trial d k N (rowRate d)) : |trialZ R f v ω| ≤ R+N*τ :=
  trialZ_le h.R1.le h.win.hv h.win.τ0.le ω

/-- The part `T ≥ 0`, for `-V_A(T)` in place of `Z`. -/
theorem PairRows.cross_pos :
    |∫ ω, -setScore v (stateA ω.1 (cutA R f ω))*(if 0 ≤ cutA R f ω then
      trialZB R f v ω (cutA R f ω)-trialZB R f v ω 0 else 0) ∂pairLaw d k n v| ≤
      800*normK*τ*Real.sqrt (∫ ω, trialZ R f v ω^2 ∂pairLaw d k n v) := by
  have hK : Continuous fun p : ℝ × ℝ => p.1-p.2 := by fun_prop
  have mV := h.mA h.mT
  have p := pos_claim h.win h.step (relK_mesh h.win h.R1 h.shift hK h.zb_bound)
    (relK_relative h.win hK.measurable h.zb_bound)
    (ψ := fun ω => -setScore v (stateA ω.1 (cutA R f ω))) mV.neg (B := N*τ)
    (fun ω => by rw [abs_neg]; exact h.bA _) normK_nonneg
    (fun b hb hb' => ((Sees.const 0).sub (sees_stopped h.win.hv h.win.τ0.le
      (b := b) (R := R) ⟨by linarith,hb'⟩ (by linarith))).congr
        (Eventually.of_forall fun ω => by dsimp only; ring))
    fun b hb hb' => h.norm_one mV (fun ω => h.bA _) h.VT4 hb.le
      (fun ω => by split_ifs <;> simp <;> positivity) fun ω hω => by
        rw [if_neg (by have := le_abs_self (cutA R f ω); linarith),mul_zero]
  have e : (∫ ω, relK R f v (fun p : ℝ × ℝ => p.1-p.2) 0 ω^2 ∂pairLaw d k n v) =
      ∫ ω, trialZ R f v ω^2 ∂pairLaw d k n v := sq_counts' h.win
  rw [e] at p
  refine le_trans (le_of_eq rfl) (p.trans (le_of_eq (by ring)))

theorem PairRows.cross_neg :
    |∫ ω, trialZ R f v ω*(if cutA R f ω < 0 then
      trialZB R f v ω (cutA R f ω)-trialZB R f v ω 0 else 0) ∂pairLaw d k n v| ≤
      1600*normK*τ*Real.sqrt (∫ ω, trialZ R f v ω^2 ∂pairLaw d k n v) := by
  have hR := h.R1
  have hτ := h.win.τ0
  have hK : Continuous fun p : ℝ × ℝ => p.1-p.2 := by fun_prop
  have m₀ := h.mA (measurable_const (a := (0:ℝ)))
  have mI (b : ℝ) : Measurable fun ω : Trial d k N (rowRate d) => if cutA R f ω < b then (1:ℝ) else 0 :=
    Measurable.ite (measurableSet_lt h.mT measurable_const) measurable_const measurable_const
  have mg (a b : ℝ) : Measurable fun x : ℝ => if x < a then x-b else 0 :=
    Measurable.ite measurableSet_Iio (measurable_id.sub_const b) measurable_const
  have p := neg_claim h.win h.step (relK_mesh h.win h.R1 h.shift hK h.zb_bound)
    (relK_relative h.win hK.measurable h.zb_bound)
    (ψ := trialZ R f v) (trialZ_measurable hR.le) h.bZ normK_nonneg
    (φ := fun a b ω => if cutA R f ω < a then cutA R f ω-b else 0)
    (φ' := fun _ b ω => (b-setScore v (stateA ω.1 0))*(if cutA R f ω < b then 1 else 0))
    (fun a b => (mg a b).comp h.mT) (fun _ b => (measurable_const.sub m₀).mul (mI b))
    (B' := fun _ b => R+|b|+N*τ)
    (fun a b ω => by
      have := h.bT ω
      split_ifs
      · refine (abs_sub _ _).trans ?_; have : 0 ≤ N*τ := by positivity
        linarith
      · rw [abs_zero]; positivity)
    (fun _ b ω => ind_le ((abs_sub _ _).trans (by linarith [h.bA (stateA ω.1 0)])) _)
    (fun a b ha hab hb => ⟨?_,?_⟩) (fun a b ha hab hb => ⟨?_,?_⟩) fun a b hab ω => ?_
  · have e : (∫ ω, relK R f v (fun p : ℝ × ℝ => p.1-p.2) 0 ω^2 ∂pairLaw d k n v) =
        ∫ ω, trialZ R f v ω^2 ∂pairLaw d k n v := sq_counts' h.win
    rw [e] at p
    exact le_trans (le_of_eq rfl) (p.trans (le_of_eq (by ring)))
  · refine (sees_min h.win h.shift (a := a) ⟨ha,by linarith⟩ (mg a b) (D := R+|b|)
      fun x hx => ?_).congr (Eventually.of_forall fun ω => ?_)
    · split_ifs
      · exact (abs_sub _ _).trans (by linarith [abs_le.mpr hx])
      · rw [abs_zero]; positivity
    · dsimp only
      rcases lt_or_ge (cutA R f ω) a with h|h
      · rw [min_eq_right h.le]
      · rw [min_eq_left h,if_neg (not_lt.mpr h),if_neg (lt_irrefl a)]
  · refine (((Sees.const b).sub (sees_score h.win.hv hτ.le (I := Set.Icc b R)
      ⟨hb,hR.le⟩)).mul ((Sees.const 1).sub (sees_ge (f := f) (b := b) (R := R)
        ⟨by linarith,by linarith⟩ (by linarith)))).congr (Eventually.of_forall fun ω => ?_)
    dsimp only
    rcases lt_or_ge (cutA R f ω) b with h|h
    · rw [if_pos h,if_neg (not_le.mpr h)]; ring
    · rw [if_neg (not_lt.mpr h),if_pos h]; ring
  · refine h.norm_one h.mT h.bT (h.T4.trans momK_large.2.2.1) (abs_nonneg b) (fun ω => ?_) fun ω hω => ?_
    · split_ifs with hω
      · nlinarith
      · rw [zero_pow two_ne_zero]; positivity
    · rw [abs_of_nonpos hb] at hω
      rw [if_neg (by have := neg_abs_le (cutA R f ω); linarith)]
  · refine cell_norm (abs_nonneg b) (W := fun ω => cutA R f ω^4+setScore v (stateA ω.1 0)^4+
      2*(1+|cutA R f ω|)^8) (((h.int h.mT h.bT 4).add (h.int m₀ (fun ω => h.bA _) 4)).add
        (h.iT8.const_mul 2)) (fun ω => ?_) ?_
    · have hs : 0 ≤ (1+|cutA R f ω|)^8 := by positivity
      split_ifs with hω
      · have h₁ : |b| ≤ |cutA R f ω| := by
          rw [abs_of_nonpos hb,abs_of_neg (by linarith)]; linarith
        have h₂ : b^2 ≤ cutA R f ω^2 := sq_le_sq.mpr h₁
        have h₃ : (1+|b|)^4 ≤ (1+|cutA R f ω|)^4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
        set x := cutA R f ω
        set y := setScore v (stateA ω.1 0)
        have h₄ : ((b-y)*1)^2 ≤ 2*x^2+2*y^2 := by nlinarith [sq_nonneg (b+y)]
        have h₅ : ((b-y)*1)^2*(1+|b|)^4 ≤ (2*x^2+2*y^2)*(1+|x|)^4 :=
          mul_le_mul h₄ h₃ (by positivity) (by positivity)
        nlinarith [sq_nonneg (x^2-(1+|x|)^4),sq_nonneg (y^2-(1+|x|)^4)]
      · rw [mul_zero,zero_pow two_ne_zero,zero_mul]; positivity
    · have i₁ : Integrable (fun ω => cutA R f ω^4+setScore v (stateA ω.1 0)^4) (pairLaw d k n v) :=
        (h.int h.mT h.bT 4).add (h.int m₀ (fun ω => h.bA _) 4)
      rw [integral_add i₁ (h.iT8.const_mul 2),
        integral_add (h.int h.mT h.bT 4) (h.int m₀ (fun ω => h.bA _) 4),integral_const_mul]
      have := h.T4; have := h.V4; have := h.T8; have := errK_nonneg; have := momK_large.1
      have := momK_large.2.1
      unfold momK; linarith
  · unfold trialZ
    set x := cutA R f ω
    set y := setScore v (stateA ω.1 0)
    rcases lt_or_ge x a with h₁|h₁
    · rw [if_pos (by linarith),if_pos h₁,if_neg (fun h => by linarith [h.1]),
        show (x-y)*1-(x-b)-(b-y)*1 = 0 by ring]; simp
    · rcases lt_or_ge x b with h₂|h₂
      · rw [if_pos h₂,if_neg (not_lt.mpr h₁),if_pos ⟨h₁,h₂⟩,
          show (x-y)*1-0-(b-y)*1 = x-b by ring,abs_of_neg (by linarith)]; linarith
      · rw [if_neg (not_lt.mpr h₂),if_neg (not_lt.mpr h₁),if_neg (fun h => by linarith [h.2])]; simp

/-- The constant of the cross term. -/
noncomputable def crossK : ℝ := 2400*normK+(errK+1)*(4+4800*momK)+2

/-- `|EZZ^T-EZZ'| ≤ C(τ+√(τH))`. -/
theorem PairRows.claim_cross :
    |(∫ ω, trialZ R f v ω*trialZB R f v ω (cutA R f ω) ∂pairLaw d k n v)-
      ∫ ω, trialZ R f v ω*trialZB R f v ω 0 ∂pairLaw d k n v| ≤
      crossK*(τ+Real.sqrt (τ*∫ ω, trialZ R f v ω^2 ∂pairLaw d k n v)) := by
  have := h.prob
  have hR := h.R1
  have hτ := h.win.τ0
  have hτ₁ : τ ≤ 1 := by linarith [h.setup.small]
  have hN : 0 ≤ N*τ := by positivity
  have hE := errK_nonneg
  have hM : 0 ≤ momK := by linarith [momK_large.2.2.2.2]
  set H := ∫ ω, trialZ R f v ω^2 ∂pairLaw d k n v with hH
  have hH₀ : 0 ≤ H := integral_nonneg fun _ => sq_nonneg _
  let X (ω : Trial d k N (rowRate d)) : ℝ := if 0 ≤ cutA R f ω then
    trialZB R f v ω (cutA R f ω)-trialZB R f v ω 0 else 0
  let Y (ω : Trial d k N (rowRate d)) : ℝ := if cutA R f ω < 0 then
    trialZB R f v ω (cutA R f ω)-trialZB R f v ω 0 else 0
  have m₀ : Measurable fun ω : Trial d k N (rowRate d) => trialZB R f v ω 0 :=
    trialZB_measurable hR.le measurable_const
  have mZ : Measurable (trialZ (d := d) (k := k) (l := rowRate d) R f v) := trialZ_measurable hR.le
  have mX : Measurable X := Measurable.ite (measurableSet_le measurable_const h.mT)
    (h.mZT.sub m₀) measurable_const
  have mY : Measurable Y := Measurable.ite (measurableSet_lt h.mT measurable_const)
    (h.mZT.sub m₀) measurable_const
  have mE : Measurable (pathErrA (d := d) (k := k) R f v) :=
    ((h.mA h.mT).sub (h.mA measurable_const)).add h.mT
  set B := 2*(R+N*τ) with hB
  have bΔ (ω : Trial d k N (rowRate d)) :
      |trialZB R f v ω (cutA R f ω)-trialZB R f v ω 0| ≤ B :=
    (abs_sub _ _).trans (by linarith [h.bZB (cutA R f ω) ω,h.bZB 0 ω])
  have bX (ω) : |X ω| ≤ B := by
    simp only [X]; split_ifs
    · exact bΔ ω
    · rw [abs_zero]; positivity
  have bY (ω) : |Y ω| ≤ B := by
    simp only [Y]; split_ifs
    · exact bΔ ω
    · rw [abs_zero]; positivity
  have bE (ω : Trial d k N (rowRate d)) : |pathErrA R f v ω| ≤ B :=
    (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) (h.bT ω)).trans (by
      linarith [h.bA (stateA ω.1 0),h.bA (stateA ω.1 (cutA R f ω))]))
  have bZ (ω : Trial d k N (rowRate d)) : |trialZ R f v ω| ≤ B := (h.bZ ω).trans (by linarith)
  have bV (ω : Trial d k N (rowRate d)) : |-setScore v (stateA ω.1 (cutA R f ω))| ≤ B := by
    rw [abs_neg]; exact (h.bA _).trans (by linarith)
  have pr {F G : Trial d k N (rowRate d) → ℝ} (mF : Measurable F) (mG : Measurable G)
      (bF : ∀ ω, |F ω| ≤ B) (bG : ∀ ω, |G ω| ≤ B) :
      Integrable (fun ω => F ω*G ω) (pairLaw d k n v) :=
    integrable_of_abs_le (B := B*B) (mF.mul mG) fun ω => by
      change |F ω*G ω| ≤ _; rw [abs_mul]
      exact mul_le_mul (bF ω) (bG ω) (abs_nonneg _) (by positivity)
  have i₁ : Integrable (fun ω => -setScore v (stateA ω.1 (cutA R f ω))*X ω) (pairLaw d k n v) :=
    pr (h.mA h.mT).neg mX bV bX
  have i₂ := pr mE mX bE bX
  have i₃ := pr mZ mY bZ bY
  have i₄ := pr mZ h.mZT bZ fun ω => (h.bZB _ ω).trans (by linarith)
  have i₅ := pr mZ m₀ bZ fun ω => (h.bZB _ ω).trans (by linarith)
  have i₁₂ : Integrable (fun ω => -setScore v (stateA ω.1 (cutA R f ω))*X ω+pathErrA R f v ω*X ω)
      (pairLaw d k n v) := i₁.add i₂
  have e : (∫ ω, trialZ R f v ω*trialZB R f v ω (cutA R f ω) ∂pairLaw d k n v)-
      ∫ ω, trialZ R f v ω*trialZB R f v ω 0 ∂pairLaw d k n v =
      (∫ ω, -setScore v (stateA ω.1 (cutA R f ω))*X ω ∂pairLaw d k n v)+
        (∫ ω, pathErrA R f v ω*X ω ∂pairLaw d k n v)+∫ ω, trialZ R f v ω*Y ω ∂pairLaw d k n v := by
    rw [← integral_sub i₄ i₅,← integral_add i₁ i₂,← integral_add i₁₂ i₃]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have h₁ : trialZB R f v ω (cutA R f ω)-trialZB R f v ω 0 = X ω+Y ω := ind_split _ _ _
    have h₂ : trialZ R f v ω = -setScore v (stateA ω.1 (cutA R f ω))+pathErrA R f v ω := by
      unfold pathErrA trialZ; ring
    dsimp only
    rw [← mul_sub,h₁,mul_add]
    nth_rewrite 1 [h₂]; ring
  have p₁ := h.cross_pos
  have p₃ := h.cross_neg
  rw [← hH] at p₁ p₃
  have p₂ := cauchy_abs (μ := pairLaw d k n v) mE mX bE bX
  have q₁ : ∫ ω, pathErrA R f v ω^2 ∂pairLaw d k n v ≤ (errK+1)*τ := sq_of_four mE bE hE hτ h.errA
  have q₂ : ∫ ω, X ω^2 ∂pairLaw d k n v ≤ 4*H+4800*momK*τ := by
    have j₁ := h.int h.mZT (fun ω => h.bZB _ ω) 2
    have j₂ := h.int m₀ (fun ω => h.bZB _ ω) 2
    have h₁ : ∫ ω, X ω^2 ∂pairLaw d k n v ≤ ∫ ω, (2*trialZB R f v ω (cutA R f ω)^2+
        2*trialZB R f v ω 0^2) ∂pairLaw d k n v := by
      refine integral_mono (h.int mX bX 2) ((j₁.const_mul 2).add (j₂.const_mul 2)) fun ω => ?_
      simp only [X]; split_ifs
      · nlinarith [sq_nonneg (trialZB R f v ω (cutA R f ω)+trialZB R f v ω 0)]
      · rw [zero_pow two_ne_zero]; positivity
    rw [integral_add (j₁.const_mul 2) (j₂.const_mul 2),integral_const_mul,integral_const_mul] at h₁
    have h₂ := h.claim_sq
    have h₃ : ∫ ω, trialZB R f v ω 0^2 ∂pairLaw d k n v = H := sq_counts' h.win
    rw [h₃] at h₁
    linarith
  set c := (errK+1)*(4+4800*momK) with hc
  have hc₁ : 1 ≤ c := by rw [hc]; nlinarith [mul_nonneg hE hM]
  have hs := Real.sqrt_nonneg (τ*H)
  have hs' := Real.sq_sqrt (mul_nonneg hτ.le hH₀)
  have r₂ : Real.sqrt (∫ ω, pathErrA R f v ω^2 ∂pairLaw d k n v)*
      Real.sqrt (∫ ω, X ω^2 ∂pairLaw d k n v) ≤ c*(τ+Real.sqrt (τ*H)) := by
    rw [← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    calc _ ≤ (errK+1)*τ*(4*H+4800*momK*τ) :=
          mul_le_mul q₁ q₂ (integral_nonneg fun _ => sq_nonneg _) (by positivity)
      _ ≤ (errK+1)*τ*((4+4800*momK)*(H+τ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [mul_nonneg hM hH₀]
      _ = c*(τ*H+τ^2) := by rw [hc]; ring
      _ ≤ c^2*(τ*H+τ^2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith
      _ ≤ c^2*(τ+Real.sqrt (τ*H))^2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          nlinarith [mul_nonneg hτ.le hs]
      _ = _ := by ring
  have r₁ : τ*Real.sqrt H ≤ Real.sqrt (τ*H) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow,Real.sq_sqrt hH₀]; nlinarith
  have hn := normK_nonneg
  have r₃ := mul_le_mul_of_nonneg_left r₁ hn
  have r₄ := mul_nonneg hn hτ.le
  rw [e]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add p₁ (p₂.trans r₂)) p₃).trans ?_)
  unfold crossK
  nlinarith
end WindowPair
