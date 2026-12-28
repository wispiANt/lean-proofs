module

public import Joined.WindowHomogeneous.PlainNode

@[expose] public section

/-! **18.7 without gain at constant size.** `NodeStep` for a node where two passing pools give a
passing pool, off a bad event of small weighted probability, and the resulting merge. -/

open MeasureTheory WindowMerge Set Filter Topology ProbabilityTheory
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

variable {N d r : ℕ → ℕ} {a b : ℕ} {v : ∀ k, Fin (N k) → ℝ} {τ H : ℕ → ℝ}
variable {P₁ P₂ P Bad : ∀ k, Finset (Fin (N k)) → Prop}

/-- The size of the clip `H = R√log(1/τ)`, as far as it is used at constant sizes. -/
structure ClipOK (τ H : ℕ → ℝ) : Prop where
  exp : ∀ᶠ k in atTop, Real.exp (-((H k)^2/2304)) ≤ (τ k)^4
  small : Tendsto (fun k => τ k*H k) atTop (𝓝 0)

/-- The error of a node without gain on the clip. -/
def clipErr (c₁ : ∀ k, CoinTest (N k) (v k) (P₁ k)) (c₂ : ∀ k, CoinTest (N k) (v k) (P₂ k))
    (Bad : ∀ k, Finset (Fin (N k)) → Prop) (d : ℕ → ℕ) (a b : ℕ) (H : ℕ → ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  (Ioc (-((a+b:ℕ)*H k)) ((a+b:ℕ)*H k)).indicator (plainErr (c₁ k) (c₂ k) (Bad k) (d k) a b (H k)) z

/-- The part of the error that does not depend on `z`. -/
def flatErr (c₁ : ∀ k, CoinTest (N k) (v k) (P₁ k)) (c₂ : ∀ k, CoinTest (N k) (v k) (P₂ k))
    (d : ℕ → ℕ) (a b : ℕ) (H : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1-(c₁ k).pass (d k) a (-(a*H k)/2))+(1-(c₂ k).pass (d k) b (-(b*H k)/2))+2*readErr (d k) a b

theorem plainErr_eq (c₁ : ∀ k, CoinTest (N k) (v k) (P₁ k)) (c₂ : ∀ k, CoinTest (N k) (v k) (P₂ k))
    (k : ℕ) (z : ℝ) : plainErr (c₁ k) (c₂ k) (Bad k) (d k) a b (H k) z =
      poolProb (d k) (a+b) (v k) z (Bad k)+flatErr c₁ c₂ d a b H k := by
  unfold plainErr flatErr; ring

theorem flatErr_nonneg (h : SeqOK N d r a b v τ H) (c₁ : ∀ k, CoinTest (N k) (v k) (P₁ k))
    (c₂ : ∀ k, CoinTest (N k) (v k) (P₂ k)) (k : ℕ) : 0 ≤ flatErr c₁ c₂ d a b H k := by
  have hs := (h.node k).geo.facts
  have hH := (h.node k).H_pos
  have hA : (0:ℝ) ≤ a*H k := by positivity
  have hB : (0:ℝ) ≤ b*H k := by positivity
  have h₁ := (c₁ k).pass_le_one (h.node k).win h.a_pos (by omega) (z := -(a*H k)/2)
    (abs_le.mpr ⟨by linarith,by linarith⟩)
  have h₂ := (c₂ k).pass_le_one (h.node k).win h.b_pos (by omega) (z := -(b*H k)/2)
    (abs_le.mpr ⟨by linarith,by linarith⟩)
  have h₃ : 0 ≤ readErr (d k) a b := by unfold readErr; positivity
  unfold flatErr; linarith

theorem flat_small (h : SeqOK N d r a b v τ H) {c₁ : ∀ k, CoinTest (N k) (v k) (P₁ k)}
    {c₂ : ∀ k, CoinTest (N k) (v k) (P₂ k)} (f₁ : FailSmall d τ H a c₁)
    (f₂ : FailSmall d τ H b c₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, flatErr c₁ c₂ d a b H k ≤ C*(τ k)^4 := by
  obtain ⟨C₁,p₁,q₁⟩ := f₁
  obtain ⟨C₂,p₂,q₂⟩ := f₂
  refine ⟨C₁+C₂+8,by linarith,?_⟩
  filter_upwards [q₁,q₂,h.err_small] with k w₁ w₂ w₃
  unfold flatErr; linarith

theorem weight_cont {p : ℝ} (hp : 0 ≤ p) : Continuous fun z : ℝ => 1+|z|^p :=
  continuous_const.add (continuous_abs.rpow_const fun _ => Or.inr hp)

/-- The weighted error of a node without gain. -/
theorem cost_split {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 3) (c₁ : ∀ k, CoinTest (N k) (v k) (P₁ k))
    (c₂ : ∀ k, CoinTest (N k) (v k) (P₂ k)) {k : ℕ} (hF : 0 ≤ flatErr c₁ c₂ d a b H k)
    (hx : 1 ≤ ((a+b:ℕ):ℝ)*H k) :
    Integrable (fun z => (1+|z|^p)*clipErr c₁ c₂ Bad d a b H k z) ∧
    (∫ z, (1+|z|^p)*clipErr c₁ c₂ Bad d a b H k z) ≤
      (∫ z in -((a+b:ℕ)*H k)..((a+b:ℕ)*H k), (1+|z|^p)*poolProb (d k) (a+b) (v k) z (Bad k))+
        4*(((a+b:ℕ):ℝ)*H k)^4*flatErr c₁ c₂ d a b H k := by
  set x := ((a+b:ℕ):ℝ)*H k
  set F := flatErr c₁ c₂ d a b H k
  have hw := weight_cont hp
  have hq : Continuous fun z => (1+|z|^p)*poolProb (d k) (a+b) (v k) z (Bad k) :=
    hw.mul (poolProb_continuous (d k) (a+b) (v k) (Bad k))
  have hF₁ : Continuous fun z : ℝ => (1+|z|^p)*F := hw.mul continuous_const
  have e : (fun z => (1+|z|^p)*clipErr c₁ c₂ Bad d a b H k z) = (Ioc (-x) x).indicator fun z =>
      (1+|z|^p)*poolProb (d k) (a+b) (v k) z (Bad k)+(1+|z|^p)*F := by
    funext z
    unfold clipErr
    by_cases hz : z ∈ Ioc (-x) x
    · rw [indicator_of_mem hz,indicator_of_mem hz,plainErr_eq]; ring
    · rw [indicator_of_notMem hz,indicator_of_notMem hz,mul_zero]
  have hc := hq.add hF₁
  rw [e]
  refine ⟨(hc.integrableOn_Ioc).integrable_indicator measurableSet_Ioc,?_⟩
  rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_add (hq.intervalIntegrable _ _)
      (hF₁.intervalIntegrable _ _)]
  refine add_le_add le_rfl ?_
  have hx₀ : 0 ≤ x := by linarith
  calc ∫ z in (-x)..x, (1+|z|^p)*F ≤ ∫ _z in (-x)..x, 2*x^3*F := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (hF₁.intervalIntegrable _ _) (by simp) fun z hz => ?_
        have h₁ : |z|^p ≤ x^3 := by
          refine (Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr hz) hp).trans ?_
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hx (by exact_mod_cast hp')
        have h₂ : 1 ≤ x^3 := one_le_pow₀ hx
        gcongr; linarith
    _ = 4*x^4*F := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring

/-- `NodeStep` for a node without gain. -/
theorem plain_step (h : SeqOK N d r a b v τ H) (hc : ClipOK τ H) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 3)
    {c₁ : ∀ k, CoinTest (N k) (v k) (P₁ k)} {c₂ : ∀ k, CoinTest (N k) (v k) (P₂ k)}
    (f₁ : FailSmall d τ H a c₁) (f₂ : FailSmall d τ H b c₂) (hP : ∀ k, RightShift (v k) (P k))
    (hbot : ∀ k S, P k S → -((a+b:ℕ):ℝ) ≤ ∑ i ∈ S, v k i)
    (hQ : ∀ k S T, Disjoint S T → P₁ k S → P₂ k T → P k (S ∪ T) ∨ Bad k (S ∪ T))
    (hB : Tendsto (fun k => ∫ z in -((a+b:ℕ)*H k)..((a+b:ℕ)*H k),
      (1+|z|^p)*poolProb (d k) (a+b) (v k) z (Bad k)) atTop (𝓝 0))
    (hH : ∀ k, 1 ≤ ((a+b:ℕ):ℝ)*H k) :
    NodeStep h c₁ c₂ P p (fun _ _ => 0) (clipErr c₁ c₂ Bad d a b H) := by
  have hF := flatErr_nonneg h c₁ c₂
  have hn (k) (z) : 0 ≤ clipErr c₁ c₂ Bad d a b H k z := by
    refine indicator_nonneg (fun z hz => ?_) z
    rw [plainErr_eq]
    exact add_nonneg (poolProb_nonneg (h.node k).win (by have := h.a_pos; omega)
      (abs_le.mpr ⟨hz.1.le,hz.2⟩) _) (hF k)
  have hcost (k) := cost_split (Bad := Bad) (p := p) hp hp' c₁ c₂ (hF k) (hH k)
  refine ⟨hP,hbot,fun _ => measurable_const,fun k => ?_,fun _ _ => le_rfl,hn,fun k => ?_,?_,
    fun k z hz => ?_,fun k z hz => ?_⟩
  · refine Measurable.indicator ?_ measurableSet_Ioc
    have : plainErr (c₁ k) (c₂ k) (Bad k) (d k) a b (H k) = fun z =>
        poolProb (d k) (a+b) (v k) z (Bad k)+flatErr c₁ c₂ d a b H k :=
      funext fun z => plainErr_eq c₁ c₂ k z
    rw [this]
    exact ((poolProb_continuous _ _ _ _).add continuous_const).measurable
  · simp only [zero_add]; exact (hcost k).1
  · simp only [zero_add]
    obtain ⟨C,hC,hC'⟩ := flat_small h f₁ f₂
    have h₁ := hB.add ((hc.small.pow 4).const_mul (4*((a+b:ℕ):ℝ)^4*C))
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero] at h₁
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
      (Eventually.of_forall fun k => integral_nonneg fun z => mul_nonneg
        (by have := Real.rpow_nonneg (abs_nonneg z) p; positivity) (hn k z)) ?_
    filter_upwards [hC'] with k hk
    refine (hcost k).2.trans (add_le_add le_rfl ?_)
    have h₂ : 0 ≤ 4*(((a+b:ℕ):ℝ)*H k)^4 := by positivity
    calc _ ≤ 4*(((a+b:ℕ):ℝ)*H k)^4*(C*(τ k)^4) := mul_le_mul_of_nonneg_left hk h₂
      _ = _ := by ring
  · rw [zero_sub,← sub_eq_add_neg]
    unfold clipErr; rw [indicator_of_mem hz]
    exact plain_survive (h.node k) (c₁ k) (c₂ k) (hQ k) hz
  · unfold clipErr; rw [indicator_of_mem hz]
    exact plain_couple (h.node k) (c₁ k) (c₂ k) (hQ k) hz

/-- **A merge without gain.** The mean of the parent is at least the sum of the means of the
children, `(M-J)/2` and minus the integrated probability of the bad event, up to `o(τ)`. -/
theorem plain_merge (h : SeqOK N d r a b v τ H) (hc : ClipOK τ H) {p q : ℝ} (hp : 2 ≤ p)
    (hp' : p ≤ 3) (hpq : p < q)
    {c₁ : ∀ k, CoinTest (N k) (v k) (P₁ k)} {c₂ : ∀ k, CoinTest (N k) (v k) (P₂ k)}
    (s₁ : FixedState N d v H a q P₁ c₁) (s₂ : FixedState N d v H b q P₂ c₂)
    (f₁ : FailSmall d τ H a c₁) (f₂ : FailSmall d τ H b c₂) (hP : ∀ k, RightShift (v k) (P k))
    (hbot : ∀ k S, P k S → -((a+b:ℕ):ℝ) ≤ ∑ i ∈ S, v k i)
    (hQ : ∀ k S T, Disjoint S T → P₁ k S → P₂ k T → P k (S ∪ T) ∨ Bad k (S ∪ T))
    (hB : Tendsto (fun k => ∫ z in -((a+b:ℕ)*H k)..((a+b:ℕ)*H k),
      (1+|z|^p)*poolProb (d k) (a+b) (v k) z (Bad k)) atTop (𝓝 0))
    (hB' : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      poolProb (d k) (a+b) (v k) (-((a+b:ℕ)*H k)/2) (Bad k) ≤ C*(τ k)^4)
    (hH : ∀ k, 1 ≤ ((a+b:ℕ):ℝ)*H k) :
    ∃ c : ∀ k, CoinTest (N k) (v k) (P k), FixedState N d v H (a+b) p P c ∧
      FailSmall d τ H (a+b) c ∧ (∀ᶠ k in atTop, Loose (c k) ∧
        Realised (N k) (d k) (v k) (H k) (a+b) p (P k) (c k)) ∧ ∀ κ : ℝ, 0 < κ → ∀ᶠ k in atTop,
        (c₁ k).mean (d k) a (a*H k)+(c₂ k).mean (d k) b (b*H k)+
          (scoreM (r k) (v k)-scoreJ (r k) (v k))/2-
          (∫ z in -((a+b:ℕ)*H k)..((a+b:ℕ)*H k), poolProb (d k) (a+b) (v k) z (Bad k))-κ*τ k ≤
            (c k).mean (d k) (a+b) ((a+b:ℕ)*H k) := by
  obtain ⟨c,w₁,w₂,w₄,w₃⟩ := fixed_merge h c₁ c₂ hp hp' hpq s₁ s₂
    (plain_step h hc (by linarith) hp' f₁ f₂ hP hbot hQ hB hH) hc.exp
    (plain_fail h f₁ f₂ hP hQ hB')
  refine ⟨c,w₁,w₂,w₄,fun κ hκ => ?_⟩
  obtain ⟨C,hC,hC'⟩ := flat_small h f₁ f₂
  have e₁ := w₃.eventually (Metric.ball_mem_nhds 0 (half_pos hκ))
  have e₂ := hc.small.const_mul (2*((a+b:ℕ):ℝ)*C)
  rw [mul_zero] at e₂
  have e₃ := h.tau.eventually (ge_mem_nhds zero_lt_one)
  filter_upwards [e₁,e₂.eventually (gt_mem_nhds (half_pos hκ)),hC',e₃] with k u₁ u₂ u₃ u₄
  have ht := (h.node k).tau_pos
  have hH' := (h.node k).H_pos
  rw [dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos ht,div_lt_iff₀ ht] at u₁
  have u₅ := (abs_lt.mp u₁).1
  have hx := (h.node k).range_nonneg
  have hq := poolProb_continuous (d k) (a+b) (v k) (Bad k)
  have e₄ : ∫ z in -((a+b:ℕ)*H k)..((a+b:ℕ)*H k), ((0:ℝ)-clipErr c₁ c₂ Bad d a b H k z) =
      -(∫ z in -((a+b:ℕ)*H k)..((a+b:ℕ)*H k), poolProb (d k) (a+b) (v k) z (Bad k))-
        2*((a+b:ℕ)*H k)*flatErr c₁ c₂ d a b H k := by
    have : ∀ z ∈ uIoc (-((a+b:ℕ)*H k)) ((a+b:ℕ)*H k), (0:ℝ)-clipErr c₁ c₂ Bad d a b H k z =
        -(poolProb (d k) (a+b) (v k) z (Bad k)+flatErr c₁ c₂ d a b H k) := by
      intro z hz
      rw [uIoc_of_le (by linarith)] at hz
      unfold clipErr; rw [indicator_of_mem hz,plainErr_eq]; ring
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ this),intervalIntegral.integral_neg,
      intervalIntegral.integral_add (hq.intervalIntegrable _ _) (by simp),
      intervalIntegral.integral_const,smul_eq_mul]
    ring
  rw [e₄] at u₅
  have e₅ : 2*((a+b:ℕ)*H k)*flatErr c₁ c₂ d a b H k ≤ κ/2*τ k := by
    calc _ ≤ 2*((a+b:ℕ)*H k)*(C*(τ k)^4) := mul_le_mul_of_nonneg_left u₃ (by linarith)
      _ = (2*((a+b:ℕ):ℝ)*C*(τ k*H k))*(τ k)^3 := by ring
      _ ≤ κ/2*(τ k)^3 := mul_le_mul_of_nonneg_right u₂.le (by positivity)
      _ ≤ κ/2*τ k := by
        have : (τ k)^3 ≤ τ k := by
          calc (τ k)^3 = τ k*(τ k)^2 := by ring
            _ ≤ τ k*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht.le u₄) ht.le
            _ = _ := mul_one _
        exact mul_le_mul_of_nonneg_left this (by linarith)
  linarith

end
end WindowHomogeneous
