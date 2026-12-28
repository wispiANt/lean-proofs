module

public import Joined.WindowPair.Excess

@[expose] public section

/-! `E(max(|S-V(U)|-2δ,0))² ≤ Cτ`. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge WindowHomogeneous Filter
open scoped BigOperators Topology

attribute [local instance] finsetMeasurable

variable {d k N n : ℕ} [NeZero d] {v : Fin N → ℝ} {τ R δ : ℝ} {f : Finset (Fin N) → ℝ}

theorem seven_sq (a b c e f g h : ℝ) :
    (a+b+c+e+f+g+h)^2 ≤ 7*(a^2+b^2+c^2+e^2+f^2+g^2+h^2) := by
  have := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 7)) (fun _ => (1:ℝ)) ![a,b,c,e,f,g,h]
  simp [Fin.sum_univ_succ] at this
  linarith

/-- A pointwise bound of the excess by the four path errors and the two ends. -/
theorem excess_point {Y A B e₁ e₂ e₃ e₄ E₁ E₂ : ℝ} (hτ : 0 < τ) (hY : Y = e₁-A+(e₃-B))
    (hA : |A| ≤ δ+τ+|e₁|+|e₂|+E₁) (hB : |B| ≤ δ+τ+|e₃|+|e₄|+E₂) (h₁ : 0 ≤ E₁) (h₂ : 0 ≤ E₂) :
    (max (|Y|-2*δ) 0)^2 ≤ 7*(4*τ^2+4*e₁^2+e₂^2+4*e₃^2+e₄^2+E₁^2+E₂^2) := by
  have h₃ : |Y| ≤ |e₁|+|A|+(|e₃|+|B|) := by
    rw [hY]; exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))
  have h₄ : max (|Y|-2*δ) 0 ≤ 2*τ+2*|e₁|+|e₂|+2*|e₃|+|e₄|+E₁+E₂ :=
    max_le (by linarith) (by positivity)
  refine (pow_le_pow_left₀ (le_max_right _ _) h₄ 2).trans ((seven_sq _ _ _ _ _ _ _).trans
    (le_of_eq ?_))
  simp only [mul_pow,sq_abs]; ring

variable (h : PairRows d k N n v τ R f)
include h

theorem PairRows.end_int {V T : Trial d k N (rowRate d) → ℝ} (mV : Measurable V) (mT : Measurable T)
    {B : ℝ} (bV : ∀ ω, |V ω| ≤ B) (bT : ∀ ω, |T ω| ≤ B)
    (hends : Real.exp (-(1/576)*(R-1)^2) ≤ τ^2) {K₁ K₂ K₃ : ℝ}
    (h₁ : ∫ ω, V ω^4 ∂pairLaw d k n v ≤ K₁) (h₂ : ∫ ω, T ω^4 ∂pairLaw d k n v ≤ K₂)
    (h₃ : ∫ ω, Real.exp (1/576*T ω^2) ∂pairLaw d k n v ≤ K₃) :
    ∫ ω, endPart R (V ω) (T ω)^2 ∂pairLaw d k n v ≤ (4*(K₁+K₂)+K₃)*τ := by
  have hτ := h.win.τ0
  have iV := h.int mV bV 4; have iT := h.int mT bT 4
  have iE := h.int_exp mT bT (c := 1/576) (by norm_num)
  have iVT : Integrable (fun ω => 4*(V ω^4+T ω^4)) (pairLaw d k n v) := (iV.add iT).const_mul 4
  have i := iVT.add iE
  refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _) (i.const_mul τ)
    (Eventually.of_forall fun ω => endPart_sq (by linarith [h.setup.large]) hτ hends (V ω) (T ω))).trans ?_
  change ∫ ω, τ*(4*(V ω^4+T ω^4)+Real.exp (1/576*T ω^2)) ∂pairLaw d k n v ≤ _
  rw [integral_const_mul,integral_add iVT iE,integral_const_mul,integral_add iV iT,mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) hτ.le

theorem PairRows.Q4 : ∫ ω, cutB R f ω (cutA R f ω)^4 ∂pairLaw d k n v ≤ 2*576^2*lastK := by
  refine (integral_mono (h.int h.mQ h.bQ 4) ((h.int_exp h.mQ h.bQ (c := 1/576)
    (by norm_num)).const_mul _) fun ω => four_exp _).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.QT_exp (by norm_num)

theorem PairRows.VB4 : ∫ ω, setScore v (stateB ω.1 0 0)^4 ∂pairLaw d k n v ≤ scoreK := by
  have := law_swap h.win (f := f) (K := fun p => p.2^4) (by fun_prop) (D := (N*τ)^4)
    fun a b _ hb => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hb 4
  exact this.trans_le h.V4

/-- The score at the cutoff, in the mean square. -/
theorem PairRows.excess (hδ : 0 ≤ δ) (hoff : ∀ U, δ < |∑ i ∈ U, v i| → f U = thresholdTest v U)
    (hends : Real.exp (-(1/576)*(R-1)^2) ≤ τ^2) :
    ∫ ω, (max (|trialSum R f ω-scoreU h.win.R0 v (trialU R ω)|-2*δ) 0)^2 ∂pairLaw d k n v ≤
      excessK*τ := by
  have := h.prob
  have hR := h.R1
  have hR₁ : 1 ≤ R := by linarith [h.setup.large]
  have hτ := h.win.τ0
  have hτ₁ : τ ≤ 1 := by linarith [h.setup.small]
  have hN : 0 ≤ N*τ := by positivity
  let T (ω : Trial d k N (rowRate d)) := cutA R f ω
  let Q (ω : Trial d k N (rowRate d)) := cutB R f ω (T ω)
  let T' (ω : Trial d k N (rowRate d)) := after R τ (T ω)
  let Q' (ω : Trial d k N (rowRate d)) := after R τ (Q ω)
  have mT : Measurable T := h.mT
  have mQ : Measurable Q := h.mQ
  have mT' : Measurable T' := (mT.add_const τ).min measurable_const
  have mQ' : Measurable Q' := (mQ.add_const τ).min measurable_const
  have aT (ω) : |T' ω| ≤ R ∧ |T' ω| ≤ |T ω|+τ := after_mem hτ.le hR.le (h.bT ω)
  have aQ (ω) : |Q' ω| ≤ R ∧ |Q' ω| ≤ |Q ω|+τ := after_mem hτ.le hR.le (h.bQ ω)
  have pT (ω) : 0 ≤ |T ω| ∧ |T ω| ≤ R := ⟨abs_nonneg _,h.bT ω⟩
  have pQ (ω) : 0 ≤ |Q ω| ∧ |Q ω| ≤ R := ⟨abs_nonneg _,h.bQ ω⟩
  let e₁ (ω : Trial d k N (rowRate d)) : ℝ := setScore v (stateA ω.1 (T ω))-setScore v (stateA ω.1 0)+T ω
  let e₂ (ω : Trial d k N (rowRate d)) : ℝ := setScore v (stateA ω.1 (T' ω))-setScore v (stateA ω.1 0)+T' ω
  let e₃ (ω : Trial d k N (rowRate d)) : ℝ :=
    setScore v (stateB ω.1 (T ω) (T ω+Q ω))-setScore v (stateB ω.1 0 0)-T ω+(T ω+Q ω)
  let e₄ (ω : Trial d k N (rowRate d)) : ℝ :=
    setScore v (stateB ω.1 (T ω) (T ω+Q' ω))-setScore v (stateB ω.1 0 0)-T ω+(T ω+Q' ω)
  let E₁ (ω : Trial d k N (rowRate d)) : ℝ := endPart R (setScore v (stateA ω.1 0)) (T ω)
  let E₂ (ω : Trial d k N (rowRate d)) : ℝ := endPart R (setScore v (stateB ω.1 0 0)) (Q ω)
  have m₀ := h.mA (measurable_const (a := (0:ℝ)))
  have mB {S Z : Trial d k N (rowRate d) → ℝ} (mS : Measurable S) (mZ : Measurable Z) :
      Measurable fun ω => setScore v (stateB ω.1 (S ω) (Z ω)) :=
    (setScore_measurable v).comp (stateB_measurable measurable_fst mS mZ)
  have mB₀ := mB (measurable_const (a := (0:ℝ))) (measurable_const (a := (0:ℝ)))
  have q₁ : ∫ ω, e₁ ω^2 ∂pairLaw d k n v ≤ pathK*τ :=
    h.pathA mT (fun ω => by change |T ω| ≤ |T ω|+|Q ω|+1; linarith [pQ ω]) fun ω => by linarith [pT ω]
  have q₂ : ∫ ω, e₂ ω^2 ∂pairLaw d k n v ≤ pathK*τ :=
    h.pathA mT' (fun ω => by change |T' ω| ≤ |T ω|+|Q ω|+1; linarith [pQ ω,aT ω])
      fun ω => by linarith [aT ω]
  have q₃ : ∫ ω, e₃ ω^2 ∂pairLaw d k n v ≤ pathK*τ :=
    h.pathB mT (mT.add mQ) (fun ω => by change |T ω| ≤ |T ω|+|Q ω|+1; linarith [pQ ω])
      (fun ω => by linarith [pT ω])
      (fun ω => by change |T ω+Q ω| ≤ |T ω|+|Q ω|+1; linarith [abs_add_le (T ω) (Q ω)])
      fun ω => (abs_add_le _ _).trans (by linarith [pT ω,pQ ω])
  have q₄ : ∫ ω, e₄ ω^2 ∂pairLaw d k n v ≤ pathK*τ :=
    h.pathB mT (mT.add mQ') (fun ω => by change |T ω| ≤ |T ω|+|Q ω|+1; linarith [pQ ω])
      (fun ω => by linarith [pT ω])
      (fun ω => by change |T ω+Q' ω| ≤ |T ω|+|Q ω|+1; linarith [abs_add_le (T ω) (Q' ω),aQ ω])
      fun ω => (abs_add_le _ _).trans (by linarith [pT ω,aQ ω])
  have hK₁ := momK_large.1
  have hK₂ := lastK_large
  have q₅ : ∫ ω, E₁ ω^2 ∂pairLaw d k n v ≤ endK*τ := by
    refine (h.end_int (B := N*τ+R) m₀ mT (fun ω => (h.bA _).trans (by linarith))
      (fun ω => by linarith [pT ω]) hends h.V4 h.T4 h.T_exp').trans ?_
    exact mul_le_mul_of_nonneg_right (by unfold endK; linarith) hτ.le
  have q₆ : ∫ ω, E₂ ω^2 ∂pairLaw d k n v ≤ endK*τ := by
    refine (h.end_int (B := N*τ+R) mB₀ mQ (fun ω => (h.bA _).trans (by linarith))
      (fun ω => by linarith [pQ ω]) hends h.VB4 h.Q4 h.QT_exp).trans ?_
    exact mul_le_mul_of_nonneg_right (by unfold endK; linarith) hτ.le
  have me₁ : Measurable e₁ := ((h.mA mT).sub m₀).add mT
  have me₂ : Measurable e₂ := ((h.mA mT').sub m₀).add mT'
  have me₃ : Measurable e₃ := (((mB mT (mT.add mQ)).sub mB₀).sub mT).add (mT.add mQ)
  have me₄ : Measurable e₄ := (((mB mT (mT.add mQ')).sub mB₀).sub mT).add (mT.add mQ')
  have mend {V X : Trial d k N (rowRate d) → ℝ} (mV : Measurable V) (mX : Measurable X) :
      Measurable fun ω => endPart R (V ω) (X ω) :=
    ((continuous_abs.measurable.comp mV).add (continuous_abs.measurable.comp mX)).mul
      (Measurable.ite (measurableSet_le measurable_const (continuous_abs.measurable.comp mX))
        measurable_const measurable_const)
  set B := 2*(N*τ)+3*R with hB
  have bA (X Y : Finset (Fin N)) (t : ℝ) (ht : |t| ≤ R) : |setScore v X-setScore v Y+t| ≤ B :=
    (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) ht).trans (by linarith [h.bA X,h.bA Y]))
  have bB (X Y : Finset (Fin N)) (s t : ℝ) (ht : |t| ≤ R) :
      |setScore v X-setScore v Y-s+(s+t)| ≤ B := by
    rw [show setScore v X-setScore v Y-s+(s+t) = setScore v X-setScore v Y+t by ring]; exact bA X Y t ht
  have bend {V X : ℝ} (hV : |V| ≤ N*τ) (hX : |X| ≤ R) : |endPart R V X| ≤ B := by
    unfold endPart
    exact ind_le (by rw [abs_of_nonneg (by positivity)]; linarith) _
  have i₁ := h.int me₁ (fun ω => bA _ _ _ (pT ω).2) 2
  have i₂ := h.int me₂ (fun ω => bA _ _ _ (aT ω).1) 2
  have i₃ := h.int me₃ (fun ω => bB _ _ _ _ (pQ ω).2) 2
  have i₄ := h.int me₄ (fun ω => bB _ _ _ _ (aQ ω).1) 2
  have i₅ : Integrable (fun ω => E₁ ω^2) (pairLaw d k n v) :=
    h.int (mend m₀ mT) (fun ω => bend (h.bA _) (pT ω).2) 2
  have i₆ : Integrable (fun ω => E₂ ω^2) (pairLaw d k n v) :=
    h.int (mend mB₀ mQ) (fun ω => bend (h.bA _) (pQ ω).2) 2
  have hpt : ∀ᵐ ω ∂pairLaw d k n v,
      (max (|trialSum R f ω-scoreU h.win.R0 v (trialU R ω)|-2*δ) 0)^2 ≤
        7*(4*τ^2+4*e₁ ω^2+e₂ ω^2+4*e₃ ω^2+e₄ ω^2+E₁ ω^2+E₂ ω^2) := by
    filter_upwards [union_score h.win,coin_pos h.win] with ω hω hc
    have hA := cut_score hR₁ hτ hτ₁ hδ h.test hoff (stateA_left ω.1) hc.1.1 hc.1.2
      (setScore v (stateA ω.1 0))
    have hB := cut_score hR₁ hτ hτ₁ hδ h.test hoff (stateB_left ω.1 (T ω)) hc.2.1 hc.2.2
      (setScore v (stateB ω.1 0 0))
    refine excess_point (A := setScore v (stateA ω.1 (T ω)))
      (B := setScore v (stateB ω.1 (T ω) (T ω+Q ω))) hτ ?_ hA ?_ (endPart_nonneg _ _ _)
        (endPart_nonneg _ _ _)
    · rw [hω]; simp only [e₁,e₃]; unfold trialSum; ring
    · have r (X : Finset (Fin N)) (y : ℝ) : setScore v X-setScore v (stateB ω.1 0 0)-T ω+(T ω+y) =
          setScore v X-setScore v (stateB ω.1 0 0)+y := by ring
      simp only [e₃,e₄,r]
      exact hB
  have j₁ : Integrable (fun ω => 4*τ^2+4*e₁ ω^2) (pairLaw d k n v) :=
    (integrable_const _).add (i₁.const_mul 4)
  have j₂ : Integrable (fun ω => 4*τ^2+4*e₁ ω^2+e₂ ω^2) (pairLaw d k n v) := j₁.add i₂
  have j₃ : Integrable (fun ω => 4*τ^2+4*e₁ ω^2+e₂ ω^2+4*e₃ ω^2) (pairLaw d k n v) :=
    j₂.add (i₃.const_mul 4)
  have j₄ : Integrable (fun ω => 4*τ^2+4*e₁ ω^2+e₂ ω^2+4*e₃ ω^2+e₄ ω^2) (pairLaw d k n v) := j₃.add i₄
  have j₅ : Integrable (fun ω => 4*τ^2+4*e₁ ω^2+e₂ ω^2+4*e₃ ω^2+e₄ ω^2+E₁ ω^2) (pairLaw d k n v) :=
    j₄.add i₅
  refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
    ((j₅.add i₆).const_mul 7) hpt).trans ?_
  change ∫ ω, 7*(4*τ^2+4*e₁ ω^2+e₂ ω^2+4*e₃ ω^2+e₄ ω^2+E₁ ω^2+E₂ ω^2) ∂pairLaw d k n v ≤ _
  rw [integral_const_mul,integral_add j₅ i₆,integral_add j₄ i₅,integral_add j₃ i₄,
    integral_add j₂ (i₃.const_mul 4),integral_add j₁ i₂,integral_add (integrable_const _)
      (i₁.const_mul 4),integral_const,probReal_univ,one_smul,integral_const_mul,
    integral_const_mul]
  have : τ^2 ≤ τ := by nlinarith
  have e : excessK*τ = 7*(4*τ+4*(pathK*τ)+pathK*τ+4*(pathK*τ)+pathK*τ+endK*τ+endK*τ) := by
    unfold excessK; ring
  rw [e]
  gcongr
end WindowPair
