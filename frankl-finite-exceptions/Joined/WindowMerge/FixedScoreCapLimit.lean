module

public import Joined.WindowMerge.FixedCapMoments
public import Joined.WindowMerge.ScoreCapAgreement
public import Joined.WindowMerge.ScoreTailBudget
public import Joined.WindowMerge.ScoreTestAgreement

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
namespace WindowMerge
private theorem bounded_cap_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hm : Measurable X) (p B : ℝ)
    (hp : 0 ≤ p) (hb : ∀ᵐ x ∂μ, |X x| ≤ B) : Integrable (fun x => |X x|^p) μ := by
  refine (integrable_const (B^p)).mono'
    ((Real.continuous_rpow_const hp).measurable.comp (continuous_abs.measurable.comp hm)).aestronglyMeasurable ?_
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) hx hp

private theorem tail_from_fourth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (V : Ω → ℝ) (R p : ℝ) (hR : 1 ≤ R)
    (hp : 2 ≤ p) (hp' : p ≤ 3) (hv : Integrable (fun x => (V x)^4) μ) :
    (∫ x, if R < |V x| then |V x|^p else 0 ∂μ) ≤ (∫ x, (V x)^4 ∂μ)/R := by
  have hr : 0 < R := by linarith
  rw [← integral_div]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (hv.div_const R) (ae_of_all _ fun x => ?_)
  · change (0:ℝ) ≤ if R < |V x| then |V x|^p else 0
    split_ifs <;> positivity
  · change (if R < |V x| then |V x|^p else 0) ≤ (V x)^4/R
    split_ifs with h
    · rw [le_div_iff₀ hr]
      have h₁ := Real.rpow_le_rpow_of_exponent_le (hR.trans h.le) hp'
      rw [Real.rpow_ofNat] at h₁
      exact (mul_le_mul h₁ h.le hr.le (by positivity)).trans_eq (by rw [← pow_succ,Even.pow_abs (by decide : Even 4)])
    positivity

private theorem displaced_tail_pair {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : Ω → ℝ → ℝ) (t U m : ℝ) (hm : 1 ≤ m)
    (ht : 0 ≤ t) (htu : t ≤ U)
    (h : ∀ z, |z| ≤ U → μ.real {x | |z|/2 ≤ |W x z+z|} ≤
      4*Real.exp (-((|z|/2)^2)/(144*m))) :
    μ.real {x | -m ≤ W x t}+μ.real {x | W x (-t) ≤ 1} ≤
      8*Real.exp (-(1/(576*m^2))*t^2) := by
  have hm' : 0 < m := by linarith
  by_cases hl : t ≤ 2*m
  · have hprob (A : Set Ω) : μ.real A ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq probReal_univ
    have he : -1/2 ≤ -(1/(576*m^2))*t^2 := by
      field_simp
      nlinarith [pow_le_pow_left₀ ht hl 2]
    linarith [Real.add_one_le_exp (-(1/(576*m^2))*t^2),hprob {x | -m ≤ W x t},
      hprob {x | W x (-t) ≤ 1}]
  have hh (z : ℝ) (hz : |z| = t) : μ.real {x | t/2 ≤ |W x z+z|} ≤
      4*Real.exp (-(1/(576*m^2))*t^2) := by
    have hh := h z (hz.le.trans htu)
    rw [hz] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg t)]
  have h₁ : {x | -m ≤ W x t} ⊆ {x | t/2 ≤ |W x t+t|} := by
    intro x hx
    exact le_trans (by change -m ≤ W x t at hx; linarith : t/2 ≤ W x t+t) (le_abs_self _)
  have h₂ : {x | W x (-t) ≤ 1} ⊆ {x | t/2 ≤ |W x (-t)+ -t|} := by
    intro x hx
    exact le_trans (by change W x (-t) ≤ 1 at hx; linarith : t/2 ≤ -(W x (-t)+ -t)) (neg_le_abs _)
  exact (add_le_add ((measureReal_mono h₁).trans (hh t (abs_of_nonneg ht)))
    ((measureReal_mono h₂).trans (hh (-t) (by rw [abs_neg,abs_of_nonneg ht])))).trans_eq (by ring)

set_option maxHeartbeats 1500000 in
open scoped NNReal in
open ProbabilityTheory Filter Topology in
theorem fixed_score_cap_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, ProbabilityMeasure (Ω n))
    (V J S : ∀ n, Ω n → ℝ) (θ U : ℕ → ℝ) (W : ∀ n, Ω n → ℝ → ℝ)
    (P : ∀ n, Ω n → ℝ → Prop) (F : ∀ n, Ω n → ℝ → Prop)
    (e : ℕ → ℝ → ℝ) (p m : ℝ) (hp : 2 ≤ p) (hp' : p ≤ 3) (hm : 1 ≤ m)
    (hV : ∀ n, Measurable (V n)) (hJ : ∀ n, Measurable (J n)) (hS : ∀ n, Measurable (S n))
    (hu : Tendsto U atTop atTop) (hθ : ∀ n, θ n ≤ m)
    (hW : ∀ n z, Measurable (fun x => W n x z)) :
    let ν (n : ℕ) := (μ n : Measure (Ω n))
    (∀ n, ∀ᵐ x ∂ν n, |J n x| ≤ U n) →
    (∀ n, ∀ᵐ x ∂ν n, |S n x| ≤ U n) →
    (∀ n, ∃ B : ℝ, ∀ᵐ x ∂ν n, |V n x| ≤ B) →
    (∀ n, (∫ x, (V n x)^4 ∂ν n) ≤ 48*Real.exp 4*m^2) →
    (∀ n x, Antitone (P n x)) →
    (∀ n, Measurable (e n)) → (∀ n z, 0 ≤ e n z) →
    (∀ n, Integrable (fun z => (1+|z|^p)*e n z)) →
    Tendsto (fun n => ∫ z, (1+|z|^p)*e n z) atTop (𝓝 0) →
    (∀ z, Tendsto (fun n => (μ n).map (fun x => W n x z)) atTop
      (𝓝 (⟨gaussianReal (-z) m.toNNReal,inferInstance⟩ : ProbabilityMeasure ℝ))) →
    (∀ z, Tendsto (fun n => (ν n).real {x | ¬ (z ≤ S n x ↔ 0 ≤ W n x z)}) atTop (𝓝 0)) →
    (∀ n z, |z| ≤ U n → (ν n).real {x | z ≤ S n x ∧ ¬ P n x z} ≤ e n z) →
    (∀ z, ∀ δ > 0, Tendsto (fun n => (ν n).real
      {x | δ < |W n x z-(V n x-z)|}) atTop (𝓝 0)) →
    (∀ n z, |z| ≤ U n → ∀ x,
      (z < J n x → F n x z) ∧ (F n x z → z ≤ J n x) ∧
      (z < J n x → -θ n ≤ W n x z) ∧ (P n x z → -θ n < W n x z → z ≤ J n x)) →
    (∀ n z, |z| ≤ U n → (ν n).real {x | |z|/2 ≤ |W n x z+z|} ≤
      4*Real.exp (-((|z|/2)^2)/(144*m))) →
    Tendsto (fun n => (∫ x, J n x ∂ν n)-(∫ x, S n x ∂ν n)) atTop (𝓝 0) →
    (∀ ε > 0, ∀ᶠ R : ℝ in atTop, ∀ᶠ n in atTop,
      (∫ x, if R < |S n x| then |S n x|^p else 0 ∂ν n) ≤ ε) →
    let C := (32*(3+48*Real.exp 4))^2
    let b (n : ℕ) := ∫ x, J n x ∂ν n
    (∀ δ > 0, ∀ᶠ n in atTop, -δ ≤ θ n) ∧
    Tendsto (fun n => ∫ x, |J n x-V n x|^p ∂ν n) atTop (𝓝 0) ∧
    (∀ z, Tendsto (fun n => (ν n).real {x | ¬ (F n x z ↔ 0 ≤ W n x z)}) atTop (𝓝 0)) ∧
    ∀ᶠ n in atTop, (∫ x, (J n x-b n)^2 ∂ν n) ≤ C*m ∧
      (∫ x, |J n x-b n|^p ∂ν n)^(2/p) ≤ C*m := by
  intro ν hJu hSu hVu h₄ hP he he₀ hi hl hlim hsw hc hw hcut htail hmean hui C b
  haveI (n : ℕ) : IsProbabilityMeasure (ν n) := inferInstanceAs (IsProbabilityMeasure (μ n : Measure (Ω n)))
  have hp₀ : 0 < p := by linarith
  have hp₁ : 1 ≤ p := by linarith
  have hm' : 0 < m := by linarith
  have hv : m.toNNReal ≠ 0 := by positivity
  choose B hB using hVu
  have hV₄ (n) : Integrable (fun x => (V n x)^4) (ν n) := by
    simpa only [Real.rpow_ofNat,Even.pow_abs (by decide : Even 4)] using
      bounded_cap_integral (ν n) (V n) (hV n) 4 (B n) (by norm_num) (hB n)
  have hdiff (n) : Integrable (fun x => |J n x-V n x|^p) (ν n) := by
    refine bounded_cap_integral (ν n) _ ((hJ n).sub (hV n)) p (U n+B n) hp₀.le ?_
    filter_upwards [hJu n,hB n] with x hx hy
    exact (abs_sub _ _).trans (add_le_add hx hy)
  have hs (z : ℝ) : Tendsto (fun n => (ν n).real {x | ¬ (z ≤ V n x ↔ z ≤ S n x)}) atTop (𝓝 0) := by
    have ha := score_cutoff_test_agreement μ V V (fun n x => W n x z) (fun n x => z ≤ V n x)
      z p hp₁ _ hv (fun n => hW n z) (hlim z) (hw z)
      (Eventually.of_forall fun n x => ⟨le_of_lt,id⟩)
      (fun n => by simp [Real.zero_rpow hp₀.ne']) (by simp [Real.zero_rpow hp₀.ne'])
    let A (n) := {x | ¬ (z ≤ V n x ↔ 0 ≤ W n x z)}
    let D (n) := {x | ¬ (z ≤ S n x ↔ 0 ≤ W n x z)}
    have hu' := probability_union_zero ν A D ha (hsw z)
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_) hu'
    intro x hx
    by_contra h
    have h' : ¬ (x ∈ A n ∨ x ∈ D n) := h
    simp only [A,D,mem_ofPred,not_or,not_not] at h'
    exact hx (h'.1.trans h'.2.symm)
  let β := 1/(576*m^2)
  have hβ : 0 < β := by unfold β; positivity
  obtain ⟨hie,hle,hwt⟩ := score_cap_gaussian_tail_budget U e β p hβ hp₁ hu he he₀ hi hl
  let err (n : ℕ) (t : ℝ) := 8*Real.exp (-β*t^2)+e n (-t)
  have hbound (n) (t : ℝ) (ht : 0 ≤ t) (htu : t ≤ U n) :
      (ν n).real {x | -m ≤ W n x t}+(e n (-t)+(ν n).real {x | W n x (-t) ≤ 1}) ≤ err n t := by
    unfold err β
    linarith only [displaced_tail_pair (ν n) (W n) t (U n) m hm ht htu (htail n)]
  have hUI (ε : ℝ) (hε : 0 < ε) : ∀ᶠ R : ℝ in atTop, ∀ᶠ n in atTop,
      (∫ x, if R/2 < |S n x| then |S n x|^p else 0 ∂ν n) ≤ ε ∧
      (∫ x, if R < |V n x| then |V n x|^p else 0 ∂ν n) ≤ ε ∧
      IntervalIntegrable (fun z => p*z^(p-1)*err n z) volume (R/2) (U n) ∧
      (∫ z in R/2..U n, p*z^(p-1)*err n z) ≤ ε := by
    have hr : Tendsto (fun R : ℝ => R/2) atTop atTop :=
      tendsto_id.atTop_div_const (by norm_num)
    filter_upwards [hr.eventually (hui ε hε),hwt ε hε,eventually_ge_atTop (1:ℝ),
      eventually_ge_atTop (48*Real.exp 4*m^2/ε)] with R ha hb hR hr'
    filter_upwards [ha,hb] with n h₁ h₂
    have hR' : 0 < R := by linarith
    refine ⟨h₁,(tail_from_fourth (ν n) (V n) R p hR hp hp' (hV₄ n)).trans ?_,h₂⟩
    rw [div_le_iff₀ hR',mul_comm]
    exact (h₄ n).trans ((div_le_iff₀ hε).mp hr')
  obtain ⟨ht,hj⟩ := score_cap_power_from_agreement ν V J S θ U W P e err p m hp hV hJ hS
    hu hθ hJu hSu hP he hie he₀ hle hs hc hw
    (fun n z hz x => (hcut n z hz x).2.2) hbound
    (fun n => bounded_cap_integral (ν n) _ (hS n) p _ hp₀.le (hSu n))
    (fun n => bounded_cap_integral (ν n) _ (hJ n) p _ hp₀.le (hJu n))
    (fun n => bounded_cap_integral (ν n) _ (hV n) p _ hp₀.le (hB n)) hmean hUI
  refine ⟨ht,hj,?_,?_⟩
  · intro z
    refine score_cutoff_test_agreement μ V J (fun n x => W n x z) (fun n x => F n x z)
      z p hp₁ _ hv (fun n => hW n z) (hlim z) (hw z) ?_ hdiff hj
    filter_upwards [hu.eventually (eventually_ge_atTop |z|)] with n hn
    exact fun x => ⟨(hcut n z hn x).1,(hcut n z hn x).2.1⟩
  filter_upwards [hj.eventually_lt_const zero_lt_one] with n hn
  exact fixed_cap_centered_moments (ν n) (V n) (J n) m p hm hp (by linarith) (hJ n)
    (hdiff n) hn.le (hV₄ n) (h₄ n)
end WindowMerge
