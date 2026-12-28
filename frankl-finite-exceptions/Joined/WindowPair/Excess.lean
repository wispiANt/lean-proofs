module

public import Joined.WindowPair.CutScore

@[expose] public section

/-! (17.1) and the bound of the score at the cutoff in the mean square. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge WindowHomogeneous Filter
open scoped BigOperators Topology

attribute [local instance] finsetMeasurable

noncomputable def tailK : ℝ := Real.exp 1*(200+lastK)
noncomputable def pathK : ℝ := readConst tailK (1/3456)+1
noncomputable def endK : ℝ := 4*(scoreK+(timeK+2*576^2*lastK))+(200+lastK)
noncomputable def excessK : ℝ := 7*(4+10*pathK+2*endK)

theorem lastK_large : 200 ≤ lastK := by
  unfold lastK; have := normK_nonneg; have : 0 ≤ 2400*normK*Real.sqrt 200 := by positivity
  linarith

theorem tailK_large : 1 ≤ tailK := by
  have := lastK_large
  have : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  unfold tailK; nlinarith

theorem pathK_large : 1 ≤ pathK := by
  have := readConst_nonneg (C := tailK) (c := 1/3456) (by norm_num)
  unfold pathK; linarith

theorem four_exp (x : ℝ) : x^4 ≤ 2*576^2*Real.exp (1/576*x^2) := by
  have h := Real.quadratic_le_exp_of_nonneg (x := 1/576*x^2) (by positivity)
  nlinarith [sq_nonneg x]

variable {d k N n : ℕ} [NeZero d] {v : Fin N → ℝ} {τ R δ : ℝ} {f : Finset (Fin N) → ℝ}

/-- The contribution of the ends of the clip is `O(τ)`. -/
theorem endPart_sq (hR : 1 ≤ R) (hτ : 0 < τ) (hends : Real.exp (-(1/576)*(R-1)^2) ≤ τ^2) (V T : ℝ) :
    endPart R V T^2 ≤ τ*(4*(V^4+T^4)+Real.exp (1/576*T^2)) := by
  unfold endPart
  split_ifs with h
  · rw [mul_one]
    have h₁ : (R-1)^2 ≤ T^2 := by rw [← sq_abs T]; exact pow_le_pow_left₀ (by linarith) h 2
    have h₂ : 1 ≤ τ^2*Real.exp (1/576*T^2) := by
      calc (1:ℝ) = Real.exp (-(1/576)*(R-1)^2)*Real.exp (1/576*(R-1)^2) := by
            rw [← Real.exp_add]; simp
        _ ≤ _ := mul_le_mul hends (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (sq_nonneg _)
    set a := |V|; set b := |T|
    have ha : a^4 = V^4 := Even.pow_abs (by decide) V
    have hb : b^4 = T^4 := Even.pow_abs (by decide) T
    have h₃ : (a+b)^4 ≤ 8*(a^4+b^4) := by
      have q₁ : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
      have q₂ := pow_le_pow_left₀ (sq_nonneg _) q₁ 2
      have q₃ : (a^2+b^2)^2 ≤ 2*(a^4+b^4) := by nlinarith [sq_nonneg (a^2-b^2)]
      calc (a+b)^4 = ((a+b)^2)^2 := by ring
        _ ≤ 4*(a^2+b^2)^2 := by linarith
        _ ≤ _ := by linarith
    have h₄ : 2*τ*(a+b)^2 ≤ τ^2*(a+b)^4+1 := by nlinarith [sq_nonneg (τ*(a+b)^2-1)]
    have hE := Real.exp_pos (1/576*T^2)
    have h₅ : τ*(a+b)^2 ≤ τ*(τ*(4*(V^4+T^4)+Real.exp (1/576*T^2))) := by
      rw [← ha,← hb]
      have := mul_le_mul_of_nonneg_left h₃ (sq_nonneg τ)
      have : 0 ≤ τ^2*Real.exp (1/576*T^2) := by positivity
      nlinarith
    exact le_of_mul_le_mul_left h₅ hτ
  · rw [mul_zero,zero_pow two_ne_zero]; positivity

variable (h : PairRows d k N n v τ R f)
include h

/-- `Q^T`. -/
theorem PairRows.mQ : Measurable fun ω : Trial d k N (rowRate d) => cutB R f ω (cutA R f ω) :=
  cutB_measurable h.R1.le h.mT

theorem PairRows.bQ (ω : Trial d k N (rowRate d)) : |cutB R f ω (cutA R f ω)| ≤ R :=
  cutB_le h.R1.le ω _

theorem PairRows.int_exp {X : Trial d k N (rowRate d) → ℝ} (mX : Measurable X) {B : ℝ}
    (hB : ∀ ω, |X ω| ≤ B) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun ω => Real.exp (c*X ω^2)) (pairLaw d k n v) := by
  have := h.prob
  refine integrable_of_abs_le (B := Real.exp (c*B^2)) ((mX.pow_const 2).const_mul _).exp fun ω => ?_
  rw [abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hc)
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB ω) 2

theorem PairRows.T_exp' : ∫ ω, Real.exp (1/576*cutA R f ω^2) ∂pairLaw d k n v ≤ 200 := by
  refine le_trans (integral_mono (h.int_exp h.mT h.bT (by norm_num))
    (h.int_exp h.mT h.bT (by norm_num)) fun ω => Real.exp_le_exp.mpr ?_) h.T_exp
  have := sq_nonneg (cutA R f ω); linarith

/-- All times of the pair have Gaussian tails. -/
theorem PairRows.time_exp {X : Trial d k N (rowRate d) → ℝ} (mX : Measurable X)
    (hX : ∀ ω, |X ω| ≤ |cutA R f ω|+|cutB R f ω (cutA R f ω)|+1) :
    ∫ ω, Real.exp (1/3456*X ω^2) ∂pairLaw d k n v ≤ tailK := by
  have i₁ := h.int_exp h.mT h.bT (c := 1/576) (by norm_num)
  have i₂ := h.int_exp h.mQ h.bQ (c := 1/576) (by norm_num)
  refine (integral_mono (h.int_exp mX (B := R+R+1) (fun ω => (hX ω).trans (by
    linarith [h.bT ω,h.bQ ω])) (by norm_num)) ((i₁.add i₂).const_mul (Real.exp 1)) fun ω => ?_).trans ?_
  · change _ ≤ Real.exp 1*(Real.exp (1/576*cutA R f ω^2)+Real.exp (1/576*cutB R f ω (cutA R f ω)^2))
    have h₁ : X ω^2 ≤ (|cutA R f ω|+|cutB R f ω (cutA R f ω)|+1)^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hX ω) 2
    have ha := sq_abs (cutA R f ω)
    have hb := sq_abs (cutB R f ω (cutA R f ω))
    set a := |cutA R f ω|
    set b := |cutB R f ω (cutA R f ω)|
    rw [← ha,← hb]
    have h₂ : (a+b+1)^2 ≤ 3*(a^2+b^2+1) := by
      nlinarith [sq_nonneg (a-b),sq_nonneg (a-1),sq_nonneg (b-1)]
    rcases le_total a b with hab|hab
    · have h₃ : Real.exp (1/3456*X ω^2) ≤ Real.exp 1*Real.exp (1/576*b^2) := by
        rw [← Real.exp_add]
        have : a^2 ≤ b^2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
        exact Real.exp_le_exp.mpr (by linarith)
      have := mul_pos (Real.exp_pos 1) (Real.exp_pos (1/576*a^2)); linarith
    · have h₃ : Real.exp (1/3456*X ω^2) ≤ Real.exp 1*Real.exp (1/576*a^2) := by
        rw [← Real.exp_add]
        have : b^2 ≤ a^2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
        exact Real.exp_le_exp.mpr (by linarith)
      have := mul_pos (Real.exp_pos 1) (Real.exp_pos (1/576*b^2)); linarith
  · change ∫ ω, Real.exp 1*(Real.exp (1/576*cutA R f ω^2)+
      Real.exp (1/576*cutB R f ω (cutA R f ω)^2)) ∂pairLaw d k n v ≤ _
    rw [integral_const_mul,integral_add i₁ i₂]
    unfold tailK
    exact mul_le_mul_of_nonneg_left (add_le_add h.T_exp' h.QT_exp) (Real.exp_pos _).le

theorem PairRows.pathB {S Z : Trial d k N (rowRate d) → ℝ} (mS : Measurable S) (mZ : Measurable Z)
    (hS : ∀ ω, |S ω| ≤ |cutA R f ω|+|cutB R f ω (cutA R f ω)|+1) (bS : ∀ ω, |S ω| ≤ 2*R)
    (hZ : ∀ ω, |Z ω| ≤ |cutA R f ω|+|cutB R f ω (cutA R f ω)|+1) (bZ : ∀ ω, |Z ω| ≤ 2*R) :
    ∫ ω, (setScore v (stateB ω.1 (S ω) (Z ω))-setScore v (stateB ω.1 0 0)-S ω+Z ω)^2
      ∂pairLaw d k n v ≤ pathK*τ := by
  have := h.prob
  have hn := h.win.Ru
  refine sq_of_four (X := fun ω => setScore v (stateB ω.1 (S ω) (Z ω))-setScore v (stateB ω.1 0 0)-
    S ω+Z ω) ((((setScore_measurable v).comp (stateB_measurable measurable_fst mS mZ)).sub
      ((setScore_measurable v).comp (stateB_measurable measurable_fst measurable_const
        measurable_const))).sub mS |>.add mZ) (B := N*τ+N*τ+2*R+2*R) (fun ω => ?_)
    (readConst_nonneg (by norm_num)) h.win.τ0
    (scoreB_fourth h.setup h.win mS mZ (fun ω => (bS ω).trans hn) (fun ω => (bZ ω).trans hn)
      (by norm_num) (h.time_exp mS hS) (h.time_exp mZ hZ))
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (h.bA _) (h.bA _))) (bS ω))) (bZ ω))

theorem PairRows.pathA {S : Trial d k N (rowRate d) → ℝ} (mS : Measurable S)
    (hS : ∀ ω, |S ω| ≤ |cutA R f ω|+|cutB R f ω (cutA R f ω)|+1) (bS : ∀ ω, |S ω| ≤ 2*R) :
    ∫ ω, (setScore v (stateA ω.1 (S ω))-setScore v (stateA ω.1 0)+S ω)^2
      ∂pairLaw d k n v ≤ pathK*τ := by
  have := h.prob
  have hn := h.win.Ru
  refine sq_of_four (X := fun ω => setScore v (stateA ω.1 (S ω))-setScore v (stateA ω.1 0)+S ω)
    (((h.mA mS).sub (h.mA measurable_const)).add mS) (B := N*τ+N*τ+2*R) (fun ω => ?_)
    (readConst_nonneg (by norm_num)) h.win.τ0
    (scoreA_fourth h.setup h.win mS (fun ω => (bS ω).trans hn) tailK_large
      (by norm_num) (h.time_exp mS hS))
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (h.bA _) (h.bA _))) (bS ω))

/-- (17.1). -/
theorem PairRows.split : ∫ ω, (trialSum R f ω-scoreU h.win.R0 v (trialU R ω)-trialZ R f v ω-
    trialZB R f v ω (cutA R f ω))^2 ∂pairLaw d k n v ≤ pathK*τ := by
  have hR := h.R1
  have b₁ (ω : Trial d k N (rowRate d)) : |cutA R f ω| ≤
      |cutA R f ω|+|cutB R f ω (cutA R f ω)|+1 := by
    have := abs_nonneg (cutB R f ω (cutA R f ω)); linarith
  have b₂ (ω : Trial d k N (rowRate d)) : |cutA R f ω| ≤ 2*R := by linarith [h.bT ω]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (h.pathB h.mT h.mT b₁ b₂ b₁ b₂)
  filter_upwards [union_score h.win] with ω hω
  rw [hω]; unfold trialSum trialZ trialZB; ring
end WindowPair
