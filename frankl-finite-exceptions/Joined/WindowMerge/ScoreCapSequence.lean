module

public import Joined.WindowMerge.FixedScoreCapLimit
public import Joined.WindowMerge.PrivateScoreCap

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal
namespace WindowMerge
private theorem cap_error_data (g e : ℕ → ℝ → ℝ) (p : ℝ) (U : ℕ → ℝ)
    (hp : 2 ≤ p) (hu : ∀ n, 0 ≤ U n)
    (he : ∀ n, Measurable (e n)) (he₀ : ∀ n z, 0 ≤ e n z) (hg₀ : ∀ n z, 0 ≤ g n z)
    (hi : ∀ n, Integrable (fun z => (1+|z|^p)*(g n z+e n z)))
    (hg : ∀ n, Measurable (g n))
    (hl : Tendsto (fun n => ∫ z, (1+|z|^p)*(g n z+e n z)) atTop (𝓝 0)) :
    (∀ n, IntervalIntegrable (fun z => g n z-e n z) volume (-U n) (U n)) ∧
    (∀ n, Integrable (fun z => (1+|z|^p)*e n z)) ∧
    Tendsto (fun n => ∫ z, (1+|z|^p)*e n z) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ z in -U n..U n, g n z-e n z) atTop (𝓝 0) := by
  let B (n : ℕ) (z : ℝ) := (1+|z|^p)*(g n z+e n z)
  have ha (n z) : 0 ≤ B n z := mul_nonneg (by positivity) (add_nonneg (hg₀ n z) (he₀ n z))
  have hd (n z) : |g n z-e n z| ≤ B n z :=
    (abs_sub _ _).trans (by
                             rw [abs_of_nonneg (hg₀ n z),abs_of_nonneg (he₀ n z)]
                             exact le_mul_of_one_le_left (add_nonneg (hg₀ n z) (he₀ n z))
                               (le_add_of_nonneg_right (by positivity)))
  have hD (n) : Integrable (fun z => g n z-e n z) :=
    (hi n).mono' ((hg n).sub (he n)).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hd n z)
  have h₀ (n z) : 0 ≤ (1+|z|^p)*e n z := mul_nonneg (by positivity) (he₀ n z)
  have h₁ (n z) : (1+|z|^p)*e n z ≤ B n z :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hg₀ n z)) (by positivity)
  have he' (n) : Integrable (fun z => (1+|z|^p)*e n z) := by
    refine (hi n).mono' ?_ (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (h₀ n z)]; exact h₁ n z)
    exact ((measurable_const.add ((Real.continuous_rpow_const (show 0 ≤ p by linarith)).measurable.comp
      continuous_abs.measurable)).mul (he n)).aestronglyMeasurable
  refine ⟨fun n => (hD n).intervalIntegrable,he',squeeze_zero (fun n => integral_nonneg (h₀ n))
    (fun n => integral_mono (he' n) (hi n) (h₁ n)) hl,?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hl
  rw [intervalIntegral.integral_of_le (neg_le_self (hu n)),Real.norm_eq_abs]
  exact abs_integral_le_integral_abs.trans ((integral_mono (hD n).abs.integrableOn
    (hi n).integrableOn (hd n)).trans (setIntegral_le_integral (hi n) (ae_of_all _ (ha n))))

private theorem target_above_bottom {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (ν : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (ν n)]
    (S : ∀ n, Ω n → ℝ) (U δ : ℕ → ℝ) (p : ℝ) (hp : 2 ≤ p)
    (hu : Tendsto U atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (hS : ∀ n, Measurable (S n)) (hSu : ∀ n, ∀ᵐ x ∂ν n, |S n x| ≤ U n)
    (hui : ∀ ε > 0, ∀ᶠ R : ℝ in atTop, ∀ᶠ n in atTop,
      (∫ x, if R < |S n x| then |S n x|^p else 0 ∂ν n) ≤ ε) :
    ∀ᶠ n in atTop, -U n ≤ (∫ x, S n x ∂ν n)+δ n := by
  obtain ⟨R,hR,hui'⟩ := ((eventually_ge_atTop (1:ℝ)).and (hui 1 zero_lt_one)).exists
  filter_upwards [hui',hu.eventually (eventually_ge_atTop (R+2)),
    hδ.eventually_const_lt (show (-1:ℝ) < 0 by norm_num)] with n hn hu' hd
  have ht := clipped_tail_power_integrable (ν n) (fun x => |S n x|)
    (continuous_abs.measurable.comp (hS n)) (U n) p (by linarith) R (by linarith) (by linarith) (hSu n)
  have he : |∫ x, S n x ∂ν n| ≤ R+1 := by
    refine abs_integral_le_integral_abs.trans ?_
    have hb : Integrable (fun x => R+(if R < |S n x| then |S n x|^p else 0)) (ν n) :=
      (integrable_const R).add ht
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) hb (ae_of_all _ fun x => ?_)).trans ?_
    · change |S n x| ≤ R+(if R < |S n x| then |S n x|^p else 0)
      split_ifs with h
      · have h' := Real.rpow_le_rpow_of_exponent_le (hR.trans h.le) (by linarith : 1 ≤ p)
        rw [Real.rpow_one] at h'
        linarith
      linarith
    rw [integral_add (integrable_const R) ht,integral_const,probReal_univ,one_smul]
    exact add_le_add le_rfl hn
  linarith [(abs_le.mp he).1]

private theorem coin_event {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (p : unitInterval)
    (E : Set Ω) :
    (ν.prod (bernoulliMeasure true false p)).real {x | x.1 ∈ E} = ν.real E := by
  rw [show {x : Ω × Bool | x.1 ∈ E} = E ×ˢ univ by ext; simp,measureReal_prod_prod,probReal_univ,mul_one]

set_option maxHeartbeats 2000000 in
open scoped NNReal in
open ProbabilityTheory Filter Topology in
theorem score_cap {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, ProbabilityMeasure (Ω n))
    (V S : ∀ n, Ω n → ℝ) (U : ℕ → ℝ) (W : ∀ n, Ω n → ℝ → ℝ)
    (P : ∀ n, Ω n → ℝ → Prop) (scores : ℕ → Finset ℝ)
    (g e : ℕ → ℝ → ℝ) (p m : ℝ) (hp : 2 ≤ p) (hp' : p ≤ 3) (hm : 1 ≤ m)
    (hV : ∀ n, Measurable (V n)) (hS : ∀ n, Measurable (S n))
    (hu : Tendsto U atTop atTop) (hu₀ : ∀ n, 0 ≤ U n)
    (hW : ∀ n z, Measurable (fun x => W n x z))
    (hP : ∀ n x, Antitone (P n x)) (hWa : ∀ n x, Antitone (W n x))
    (hPm : ∀ n z, MeasurableSet {x | P n x z}) (hscore : ∀ n x z, W n x z ∈ scores n)
    (hpass : ∀ n x z, P n x z → -m ≤ W n x z)
    (he : ∀ n, Measurable (e n)) (he₀ : ∀ n z, 0 ≤ e n z) (hg₀ : ∀ n z, 0 ≤ g n z)
    (hi : ∀ n, Integrable (fun z => (1+|z|^p)*(g n z+e n z)))
    (hg : ∀ n, Measurable (g n))
    (hl : Tendsto (fun n => ∫ z, (1+|z|^p)*(g n z+e n z)) atTop (𝓝 0))
    (hlim : ∀ z, Tendsto (fun n => (μ n).map (fun x => W n x z)) atTop
      (𝓝 (⟨gaussianReal (-z) m.toNNReal,inferInstance⟩ : ProbabilityMeasure ℝ))) :
    let ν (n : ℕ) := (μ n : Measure (Ω n))
    let target (n : ℕ) := (∫ x, S n x ∂ν n)+(∫ z in -U n..U n, g n z-e n z)
    (∀ n, ∀ᵐ x ∂ν n, |S n x| ≤ U n) →
    (∀ n, ∃ B : ℝ, ∀ᵐ x ∂ν n, |V n x| ≤ B) →
    (∀ n, (∫ x, (V n x)^4 ∂ν n) ≤ 48*Real.exp 4*m^2) →
    (∀ n z, |z| ≤ U n → measuredCutoffTail (ν n) (S n) z+(g n z-e n z) ≤
      measuredCutoffTail (ν n) (fun x => parentClipCutoff (P n x) (-U n) (U n)) z) →
    (∀ z, Tendsto (fun n => (ν n).real {x | ¬ (z ≤ S n x ↔ 0 ≤ W n x z)}) atTop (𝓝 0)) →
    (∀ n z, |z| ≤ U n → (ν n).real {x | z ≤ S n x ∧ ¬ P n x z} ≤ e n z) →
    (∀ z, ∀ δ > 0, Tendsto (fun n => (ν n).real
      {x | δ < |W n x z-(V n x-z)|}) atTop (𝓝 0)) →
    (∀ n z, |z| ≤ U n → (ν n).real {x | |z|/2 ≤ |W n x z+z|} ≤
      4*Real.exp (-((|z|/2)^2)/(144*m))) →
    (∀ ε > 0, ∀ᶠ R : ℝ in atTop, ∀ᶠ n in atTop,
      (∫ x, if R < |S n x| then |S n x|^p else 0 ∂ν n) ≤ ε) →
    ∃ (θ : ℕ → ℝ) (coin : ℕ → unitInterval),
      let η (n : ℕ) := (ν n).prod (bernoulliMeasure true false (coin n))
      let F (n : ℕ) (x : Ω n × Bool) := scoreTieTest (P n x.1) (W n x.1) (-θ n) x.2
      let J (n : ℕ) (x : Ω n × Bool) := parentClipCutoff (F n x) (-U n) (U n)
      let C := (32*(3+48*Real.exp 4))^2
      (∀ n, θ n ≤ m ∧ Measurable (J n) ∧ (∀ x, Antitone (F n x)) ∧
        (∀ x y c z, (P n x z → P n y z) → W n x z ≤ W n y z → F n (x,c) z → F n (y,c) z)) ∧
      (∀ δ > 0, ∀ᶠ n in atTop, -δ ≤ θ n) ∧
      Tendsto (fun n => ∫ x, |J n x-V n x.1|^p ∂η n) atTop (𝓝 0) ∧
      (∀ z, Tendsto (fun n => (η n).real {x | ¬ (F n x z ↔ 0 ≤ W n x.1 z)}) atTop (𝓝 0)) ∧
      ∀ᶠ n in atTop, (∫ x, J n x ∂η n) = target n ∧
        (∫ x, (J n x-target n)^2 ∂η n) ≤ C*m ∧
        (∫ x, |J n x-target n|^p ∂η n)^(2/p) ≤ C*m := by
  intro ν target hSu hVu h₄ hdiff hsw hc hw htail hui
  haveI (n : ℕ) : IsProbabilityMeasure (ν n) := inferInstanceAs (IsProbabilityMeasure (μ n : Measure (Ω n)))
  obtain ⟨hd,he',hle,hδ⟩ := cap_error_data g e p U hp hu₀ he he₀ hg₀ hi hg hl
  have ht : ∀ᶠ n in atTop, -U n ≤ target n :=
    target_above_bottom ν S U _ p hp hu hδ hS hSu hui
  have hne (n) : (scores n).Nonempty := by
    obtain ⟨x⟩ := (nonempty_of_isProbabilityMeasure (ν n))
    exact ⟨_,hscore n x 0⟩
  have hc₀ (n) := private_score_cap_clamped (ν n) (ν n) (P n) (W n) (S n) (scores n) (hne n)
    (-U n) (U n) m (neg_le_self (hu₀ n)) (hP n) (hWa n) (hPm n) (hW n)
    (hscore n) (hpass n) (hS n) ((hSu n).mono fun _ h => abs_le.mp h)
    (g n) (e n) (hd n) (fun z h => hdiff n z (abs_le.mpr h))
  choose θ hθ coin hcoin using hc₀
  refine ⟨θ,coin,?_⟩
  intro η F J C
  haveI (n : ℕ) : IsProbabilityMeasure (η n) := by unfold η; infer_instance
  let ρ (n : ℕ) : ProbabilityMeasure (Ω n × Bool) := ⟨η n,inferInstance⟩
  let V' (n) (x : Ω n × Bool) := V n x.1
  let S' (n) (x : Ω n × Bool) := S n x.1
  let P' (n) (x : Ω n × Bool) := P n x.1
  let W' (n) (x : Ω n × Bool) := W n x.1
  have heq (n) (f : Ω n → ℝ) : (∫ x, f x.1 ∂η n) = ∫ x, f x ∂ν n := by
    unfold η
    rw [integral_fun_fst,probReal_univ,one_smul]
  have heq' (n) (E : Set (Ω n)) : (η n).real {x | x.1 ∈ E} = (ν n).real E :=
    coin_event _ _ _
  have hfst (n) : MeasurePreserving Prod.fst (η n) (ν n) := measurePreserving_fst
  have hlim' (z : ℝ) : Tendsto (fun n => (ρ n).map (fun x => W' n x z)) atTop
      (𝓝 (⟨gaussianReal (-z) m.toNNReal,inferInstance⟩ : ProbabilityMeasure ℝ)) := by
    refine (hlim z).congr' (Eventually.of_forall fun n => ?_)
    apply Subtype.ext
    exact (congrArg (Measure.map (fun x => W n x z)) (hfst n).map_eq.symm).trans
      (Measure.map_map (hW n z) measurable_fst)
  have hmean : ∀ᶠ n in atTop, (∫ x, J n x ∂η n) = target n :=
    ht.mono fun n hn => (hcoin n).2.2.1.trans (max_eq_right hn)
  have hm' : Tendsto (fun n => (∫ x, J n x ∂η n)-(∫ x, S' n x ∂η n)) atTop (𝓝 0) := by
    refine hδ.congr' (hmean.mono fun n hn => ?_)
    unfold S'
    dsimp only
    rw [hn,heq n (S n)]
    unfold target
    rw [add_sub_cancel_left]
  have hsc := fixed_score_cap_limit ρ V' J S' θ U W' P' F e p m hp hp' hm
    (fun n => (hV n).comp measurable_fst) (fun n => (hcoin n).1) (fun n => (hS n).comp measurable_fst)
    hu hθ (fun n z => (hW n z).comp measurable_fst)
    (fun n => ae_of_all _ fun x => abs_le.mpr (parent_clip_cutoff_mem _ _ _ (neg_le_self (hu₀ n))))
    (fun n => (hfst n).quasiMeasurePreserving.ae (hSu n))
    (fun n => (hVu n).imp fun B h => (hfst n).quasiMeasurePreserving.ae h)
    (fun n => (heq n (fun x => (V n x)^4)).trans_le (h₄ n))
    (fun n x => hP n x.1) he he₀ he' hle hlim'
    (fun z => (hsw z).congr' (Eventually.of_forall fun n =>
      (heq' n {x | ¬ (z ≤ S n x ↔ 0 ≤ W n x z)}).symm))
    (fun n z hz => (heq' n {x | z ≤ S n x ∧ ¬ P n x z}).trans_le (hc n z hz))
    (fun z δ hδ => (hw z δ hδ).congr' (Eventually.of_forall fun n =>
      (heq' n {x | δ < |W n x z-(V n x-z)|}).symm))
    (fun n z hz x => (hcoin n).2.2.2.1 x z (abs_le.mp hz))
    (fun n z hz => (heq' n {x | |z|/2 ≤ |W n x z+z|}).trans_le (htail n z hz))
    hm' (fun ε hε => (hui ε hε).mono fun R hR => hR.mono fun n hn =>
      (heq n (fun x => if R < |S n x| then |S n x|^p else 0)).trans_le hn)
  obtain ⟨hpin,hpow,hag,hb⟩ := hsc
  refine ⟨fun n => ⟨hθ n,(hcoin n).1,(hcoin n).2.1,(hcoin n).2.2.2.2⟩,hpin,hpow,hag,?_⟩
  filter_upwards [hmean,hb] with n hmn hn
  refine ⟨hmn,?_⟩
  rw [← hmn]
  exact hn
end WindowMerge
