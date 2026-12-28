module

public import Joined.WindowPair.Claim
public import Joined.WindowPair.Moments
public import Joined.WindowPair.Stopped

@[expose] public section

/-! The claim of 17.1: replacing `Z^T` by `Z⁰` in `E(Z^T)²` and in `EZZ^T`. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge WindowHomogeneous Filter
open scoped BigOperators Topology

attribute [local instance] finsetMeasurable

variable {d k N n : ℕ} [NeZero d] {v : Fin N → ℝ} {τ R : ℝ} {f : Finset (Fin N) → ℝ}

noncomputable def normK : ℝ := Real.sqrt momK

theorem normK_sq : normK^2 = momK := Real.sq_sqrt (by linarith [momK_large.2.2.2.2])
theorem normK_nonneg : 0 ≤ normK := Real.sqrt_nonneg _

/-- The norm of a function which is small where `|T|` is not large. -/
theorem cell_norm {μ : Measure (Trial d k N (rowRate d))} {Y W : Trial d k N (rowRate d) → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (iW : Integrable W μ) (hY : ∀ ω, Y ω^2*(1+c)^4 ≤ W ω) (hW : ∫ ω, W ω ∂μ ≤ momK) :
    ∫ ω, Y ω^2 ∂μ ≤ (normK/(1+c)^2)^2 := by
  have hp : 0 < (1+c)^4 := by positivity
  rw [div_pow,normK_sq,← pow_mul,le_div_iff₀ hp,← integral_mul_const]
  exact (integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity) iW
    (Eventually.of_forall hY)).trans hW

theorem weight_le {x y c t : ℝ} (hc : 0 ≤ c) (hy : y^2 ≤ x^2) (hy₀ : t < c → y = 0) :
    y^2*(1+c)^4 ≤ 1/2*(x^4+(1+t)^8) := by
  rcases lt_or_ge t c with h|h
  · rw [hy₀ h]
    have : 0 ≤ x^4 := by positivity
    have : 0 ≤ (1+t)^8 := by positivity
    linarith
  · have h₁ : (1+c)^4 ≤ (1+t)^4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h₂ : y^2*(1+c)^4 ≤ x^2*(1+t)^4 :=
      mul_le_mul hy h₁ (by positivity) (sq_nonneg _)
    nlinarith [sq_nonneg (x^2-(1+t)^4)]

variable (h : PairRows d k N n v τ R f)
include h

theorem PairRows.iT8 : Integrable (fun ω => (1+|cutA R f ω|)^8) (pairLaw d k n v) :=
  h.int (X := fun ω => 1+|cutA R f ω|) (B := 1+R) (measurable_const.add
    (continuous_abs.measurable.comp h.mT)) (fun ω => by
      rw [abs_of_nonneg (by positivity)]; linarith [h.bT ω]) 8

/-- The cell norm for one variable with a fourth moment. -/
theorem PairRows.norm_one {X Y : Trial d k N (rowRate d) → ℝ} (mX : Measurable X) {B : ℝ}
    (bX : ∀ ω, |X ω| ≤ B) (hX : ∫ ω, X ω^4 ∂pairLaw d k n v ≤ momK) {c : ℝ} (hc : 0 ≤ c)
    (hY : ∀ ω, Y ω^2 ≤ X ω^2) (hY₀ : ∀ ω, |cutA R f ω| < c → Y ω = 0) :
    ∫ ω, Y ω^2 ∂pairLaw d k n v ≤ (normK/(1+c)^2)^2 := by
  refine cell_norm hc (((h.int mX bX 4).add h.iT8).const_mul (1/2))
    (fun ω => weight_le hc (hY ω) (hY₀ ω)) ?_
  change ∫ ω, 1/2*(X ω^4+(1+|cutA R f ω|)^8) ∂pairLaw d k n v ≤ momK
  rw [integral_const_mul,integral_add (h.int mX bX 4) h.iT8]
  linarith [h.T8,momK_large.2.2.1]

omit h in
theorem ind_split (t x y : ℝ) : x-y = (if 0 ≤ t then x-y else 0)+(if t < 0 then x-y else 0) := by
  rcases lt_or_ge t 0 with h|h
  · rw [if_neg (not_le.mpr h),if_pos h,zero_add]
  · rw [if_pos h,if_neg (not_lt.mpr h),add_zero]

/-- The claim for `ψ = 1`. -/
theorem PairRows.claim_one {K : ℝ × ℝ → ℝ} (hK : Continuous K) {D : ℝ}
    (hD : ∀ a b, |a| ≤ R → |b| ≤ N*τ → |K (a,b)| ≤ D) :
    |(∫ ω, relK R f v K (cutA R f ω) ω ∂pairLaw d k n v)-∫ ω, relK R f v K 0 ω ∂pairLaw d k n v| ≤
      2400*normK*τ*Real.sqrt (∫ ω, relK R f v K 0 ω^2 ∂pairLaw d k n v) := by
  have := h.prob
  have hR := h.R1
  have hm := relK_mesh h.win hR h.shift hK hD
  have hG := relK_relative (P := pairLaw d k n v) (f := f) h.win hK.measurable hD
  have one : ∫ ω : Trial d k N (rowRate d), (1:ℝ)^4 ∂pairLaw d k n v ≤ momK := by
    simpa using momK_large.2.2.2.2
  have n₁ {Y : Trial d k N (rowRate d) → ℝ} {c : ℝ} (hc : 0 ≤ c) (hY : ∀ ω, Y ω^2 ≤ 1)
      (hY₀ : ∀ ω, |cutA R f ω| < c → Y ω = 0) :=
    h.norm_one (X := fun _ => 1) measurable_const (B := 1) (fun _ => by simp) one hc
      (fun ω => by simpa using hY ω) hY₀
  have sq (p : Prop) [Decidable p] : (1*(if p then (1:ℝ) else 0))^2 ≤ 1 := by split_ifs <;> norm_num
  have p₁ := pos_claim h.win h.step hm hG (ψ := fun _ => 1) measurable_const (B := 1)
    (fun _ => by simp) normK_nonneg
    (fun b hb hb' => (Sees.const 1).mul (sees_ge ⟨by linarith,hb'⟩ (by linarith)))
    fun b hb hb' => n₁ hb.le (fun ω => sq _) fun ω hω => by
      rw [if_neg (by have := le_abs_self (cutA R f ω); linarith),mul_zero]
  have mI (b : ℝ) : Measurable fun ω : Trial d k N (rowRate d) => if cutA R f ω < b then (1:ℝ) else 0 :=
    Measurable.ite (measurableSet_lt h.mT measurable_const) measurable_const measurable_const
  have p₂ := neg_claim h.win h.step hm hG (ψ := fun _ => 1) measurable_const (B := 1)
    (fun _ => by simp) normK_nonneg (φ := fun _ _ _ => 0)
    (φ' := fun _ b ω => 1*(if cutA R f ω < b then 1 else 0)) (fun _ _ => measurable_const)
    (fun _ b => measurable_const.mul (mI b)) (B' := fun _ _ => 1) (fun _ _ _ => by simp)
    (fun _ _ _ => ind_le (by simp) _)
    (fun a b ha hab hb => ⟨Sees.const 0,((Sees.const 1).sub (sees_ge (f := f) (b := b) (R := R)
      ⟨by linarith,by linarith⟩ (by linarith))).congr (Eventually.of_forall fun ω => by
        dsimp only
        rcases lt_or_ge (cutA R f ω) b with h|h
        · rw [if_pos h,if_neg (not_le.mpr h)]; ring
        · rw [if_neg (not_lt.mpr h),if_pos h]; ring)⟩)
    (fun a b ha hab hb => ⟨by simp; positivity,n₁ (abs_nonneg b) (fun ω => sq _) fun ω hω => by
      rw [if_neg (by
        rw [abs_of_nonpos hb] at hω; have := neg_abs_le (cutA R f ω); linarith),mul_zero]⟩)
    fun a b hab ω => by
      rw [sub_zero,sub_self,abs_zero]
      split_ifs <;> linarith
  have mT := relK_measurable (f := f) (v := v) hR.le hK.measurable h.mT
  have m₀ := relK_measurable (f := f) (v := v) (l := rowRate d) (d := d) (k := k) hR.le hK.measurable
    (measurable_const (a := (0:ℝ)))
  have bT := fun ω : Trial d k N (rowRate d) => relK_le (f := f) h.win hD (cutA R f ω) ω
  have b₀ := fun ω : Trial d k N (rowRate d) => relK_le (f := f) h.win hD 0 ω
  have iT := integrable_of_abs_le (μ := pairLaw d k n v) mT bT
  have i₀ := integrable_of_abs_le (μ := pairLaw d k n v) m₀ b₀
  have i₁ : Integrable (fun ω => 1*(if 0 ≤ cutA R f ω then relK R f v K (cutA R f ω) ω-relK R f v K 0 ω
      else 0)) (pairLaw d k n v) := by
    simp only [one_mul]
    exact (iT.sub i₀).indicator (measurableSet_le measurable_const h.mT)
  have i₂ : Integrable (fun ω => 1*(if cutA R f ω < 0 then relK R f v K (cutA R f ω) ω-relK R f v K 0 ω
      else 0)) (pairLaw d k n v) := by
    simp only [one_mul]
    exact (iT.sub i₀).indicator (measurableSet_lt h.mT measurable_const)
  have e : (∫ ω, relK R f v K (cutA R f ω) ω ∂pairLaw d k n v)-∫ ω, relK R f v K 0 ω ∂pairLaw d k n v =
      (∫ ω, 1*(if 0 ≤ cutA R f ω then relK R f v K (cutA R f ω) ω-relK R f v K 0 ω else 0)
        ∂pairLaw d k n v)+∫ ω, 1*(if cutA R f ω < 0 then relK R f v K (cutA R f ω) ω-relK R f v K 0 ω
          else 0) ∂pairLaw d k n v := by
    rw [← integral_sub iT i₀,← integral_add i₁ i₂]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [one_mul]
    exact ind_split _ _ _
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add p₁ p₂).trans (le_of_eq ?_))
  ring

/-- `E(Z^T)² = EZ²+O(τ)`. -/
theorem PairRows.claim_sq' : |(∫ ω, trialZB R f v ω (cutA R f ω)^2 ∂pairLaw d k n v)-
    ∫ ω, trialZ R f v ω^2 ∂pairLaw d k n v| ≤ 2400*momK*τ := by
  have hτ := h.win.τ0
  have h₁ := h.claim_one (K := fun p => (p.1-p.2)^2) (by fun_prop) (D := (R+N*τ)^2) fun a b ha hb => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ha hb)) 2
  have e (ω : Trial d k N (rowRate d)) : relK R f v (fun p => (p.1-p.2)^2) 0 ω^2 =
      trialZB R f v ω 0^4 := by unfold relK trialZB; ring
  simp only [e] at h₁
  have h₂ : Real.sqrt (∫ ω, trialZB R f v ω 0^4 ∂pairLaw d k n v) ≤ normK := Real.sqrt_le_sqrt h.ZB4
  have h₃ := h₁
  have h₄ : 2400*normK*τ*Real.sqrt (∫ ω, trialZB R f v ω 0^4 ∂pairLaw d k n v) ≤ 2400*momK*τ := by
    rw [← normK_sq]
    have := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2400*normK*τ by have := normK_nonneg; positivity)
    linarith
  have h₅ : (∫ ω, relK R f v (fun p => (p.1-p.2)^2) 0 ω ∂pairLaw d k n v) =
      ∫ ω, trialZ R f v ω^2 ∂pairLaw d k n v := sq_counts' h.win
  rw [h₅] at h₃
  have h₆ : (∫ ω, relK R f v (fun p => (p.1-p.2)^2) (cutA R f ω) ω ∂pairLaw d k n v) =
      ∫ ω, trialZB R f v ω (cutA R f ω)^2 ∂pairLaw d k n v := rfl
  rw [h₆] at h₃
  linarith

theorem PairRows.claim_sq : ∫ ω, trialZB R f v ω (cutA R f ω)^2 ∂pairLaw d k n v ≤
    (∫ ω, trialZ R f v ω^2 ∂pairLaw d k n v)+2400*momK*τ := by
  have := (le_abs_self _).trans h.claim_sq'
  linarith

omit h in
/-- The bound for `E exp((Q^T)²/576)`. -/
noncomputable def lastK : ℝ := 200+2400*normK*Real.sqrt 200

theorem PairRows.QT_exp :
    ∫ ω, Real.exp (1/576*cutB R f ω (cutA R f ω)^2) ∂pairLaw d k n v ≤ lastK := by
  have := h.prob
  have hτ := h.win.τ0
  have hτ₁ : τ ≤ 1 := by linarith [h.setup.small]
  have sqR {a : ℝ} (ha : |a| ≤ R) : a^2 ≤ R^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have h₁ := h.claim_one (K := fun p => Real.exp (1/576*p.1^2)) (by fun_prop)
    (D := Real.exp (1/576*R^2)) fun a b ha hb => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sqR ha) (by norm_num))
  have e (ω : Trial d k N (rowRate d)) : relK R f v (fun p => Real.exp (1/576*p.1^2)) 0 ω^2 =
      Real.exp (1/288*cutB R f ω 0^2) := by
    unfold relK; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  simp only [e] at h₁
  have h₂ := Real.sqrt_le_sqrt h.Q_exp
  have h₃ := (le_abs_self _).trans h₁
  have h₄ : 2400*normK*τ*Real.sqrt (∫ ω, Real.exp (1/288*cutB R f ω 0^2) ∂pairLaw d k n v) ≤
      2400*normK*Real.sqrt 200 := by
    have hn := normK_nonneg
    refine mul_le_mul ?_ h₂ (Real.sqrt_nonneg _) (by positivity)
    exact mul_le_of_le_one_right (by positivity) hτ₁
  have h₅ : (∫ ω, relK R f v (fun p => Real.exp (1/576*p.1^2)) 0 ω ∂pairLaw d k n v) ≤ 200 := by
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun ω => (Real.exp_pos _).le)
      (integrable_of_abs_le (B := Real.exp (1/288*R^2)) (((cutB_measurable h.R1.le
        measurable_const).pow_const 2).const_mul _).exp fun ω => ?_)
      (Eventually.of_forall fun ω => ?_)) h.Q_exp
    · rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sqR (cutB_le h.R1.le ω 0)) (by norm_num))
    · refine Real.exp_le_exp.mpr ?_
      change 1/576*cutB R f ω 0^2 ≤ _
      linarith [sq_nonneg (cutB R f ω 0)]
  have h₆ : (∫ ω, relK R f v (fun p => Real.exp (1/576*p.1^2)) (cutA R f ω) ω ∂pairLaw d k n v) =
      ∫ ω, Real.exp (1/576*cutB R f ω (cutA R f ω)^2) ∂pairLaw d k n v := rfl
  rw [h₆] at h₃
  unfold lastK
  linarith
end WindowPair
