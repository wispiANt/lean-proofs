module

public import Joined.WindowMerge.ChildSplitAgreement
public import Joined.WindowMerge.ContinuousSplitTail
public import Joined.WindowMerge.ScoreCapSequence

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal
namespace WindowMerge
set_option maxHeartbeats 1400000 in
open scoped NNReal in
open ProbabilityTheory Filter Topology in
theorem child_score_cap {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, ProbabilityMeasure (Ω n))
    (a b : ℝ≥0) (hpos : a+b ≠ 0)
    (A B X : ∀ n, Ω n → ℝ) (Y W F₀ : ∀ n, Ω n → ℝ → ℝ) (U : ℕ → ℝ)
    (P : ∀ n, Ω n → ℝ → Prop) (scores : ℕ → Finset ℝ)
    (g e : ℕ → ℝ → ℝ) (p m : ℝ) (hp : 2 ≤ p) (hp' : p ≤ 3) (hm : 1 ≤ m)
    (hm' : m.toNNReal = a+b)
    (hAB : ∀ n, Measurable (fun x => (A n x,B n x)))
    (hlaw : Tendsto (fun n => (μ n).map (fun x => (A n x,B n x))) atTop
      (𝓝 (⟨(gaussianReal 0 a).prod (gaussianReal 0 b),inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ))))
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n s, Measurable (fun x => Y n x s))
    (hS : ∀ n, Measurable (fun x => X n x+Y n x (X n x)))
    (hu : Tendsto U atTop atTop) (hu₀ : ∀ n, 0 ≤ U n)
    (hW : ∀ n z, Measurable (fun x => W n x z))
    (hP : ∀ n x, Antitone (P n x)) (hWa : ∀ n x, Antitone (W n x))
    (hPm : ∀ n z, MeasurableSet {x | P n x z}) (hscore : ∀ n x z, W n x z ∈ scores n)
    (hpass : ∀ n x z, P n x z → -m ≤ W n x z)
    (he : ∀ n, Measurable (e n)) (he₀ : ∀ n z, 0 ≤ e n z) (hg₀ : ∀ n z, 0 ≤ g n z)
    (hi : ∀ n, Integrable (fun z => (1+|z|^p)*(g n z+e n z)))
    (hg : ∀ n, Measurable (g n))
    (hl : Tendsto (fun n => ∫ z, (1+|z|^p)*(g n z+e n z)) atTop (𝓝 0)) :
    let V (n) (x : Ω n) := A n x+B n x
    let S (n) (x : Ω n) := X n x+Y n x (X n x)
    let ν (n : ℕ) := (μ n : Measure (Ω n))
    let target (n : ℕ) := (∫ x, S n x ∂ν n)+(∫ z in -U n..U n, g n z-e n z)
    (∀ n, ∀ᵐ x ∂ν n, ∀ s, |X n x|+|Y n x s| ≤ U n) →
    (∀ n, ∀ᵐ x ∂ν n, Monotone (fun s => s+Y n x s)) →
    (∀ n s, (ν n).map (fun x => Y n x s) = (ν n).map (fun x => Y n x 0)) →
    (∀ n, ∃ B : ℝ, ∀ᵐ x ∂ν n, |V n x| ≤ B) →
    (∀ n, (∫ x, (V n x)^4 ∂ν n) ≤ 48*Real.exp 4*m^2) →
    (∀ n z, |z| ≤ U n → measuredCutoffTail (ν n) (S n) z+(g n z-e n z) ≤
      measuredCutoffTail (ν n) (fun x => parentClipCutoff (P n x) (-U n) (U n)) z) →
    (∀ s, ∀ δ > 0, Tendsto (fun n => (ν n).real
      {x | δ < |F₀ n x s-(A n x-s)|}) atTop (𝓝 0)) →
    (∀ s, Tendsto (fun n => (ν n).real {x | ¬ (s ≤ X n x ↔ 0 ≤ F₀ n x s)}) atTop (𝓝 0)) →
    (∀ s t, Tendsto (fun n => (ν n).real
      {x | ¬ (t ≤ Y n x s ↔ 0 ≤ W n x (s+t)-F₀ n x s)}) atTop (𝓝 0)) →
    (∀ n z, |z| ≤ U n → (ν n).real {x | z ≤ S n x ∧ ¬ P n x z} ≤ e n z) →
    (∀ z, ∀ δ > 0, Tendsto (fun n => (ν n).real
      {x | δ < |W n x z-(V n x-z)|}) atTop (𝓝 0)) →
    (∀ n z, |z| ≤ U n → (ν n).real {x | |z|/2 ≤ |W n x z+z|} ≤
      4*Real.exp (-((|z|/2)^2)/(144*m))) →
    (∀ ε > 0, ∀ᶠ R : ℝ in atTop, ∀ᶠ n in atTop,
      (∫ x, if R < |X n x| then |X n x|^p else 0 ∂ν n) ≤ ε) →
    (∀ ε > 0, ∀ᶠ R : ℝ in atTop, ∀ᶠ n in atTop,
      (∫ x, if R < |Y n x 0| then |Y n x 0|^p else 0 ∂ν n) ≤ ε) →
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
  intro V S ν target hb hmono hfixed hVu h₄ hdiff hf hx hy hc hw htail huiX huiY
  haveI (n : ℕ) : IsProbabilityMeasure (ν n) :=
    inferInstanceAs (IsProbabilityMeasure (μ n : Measure (Ω n)))
  have hlim := child_split_agreement μ a b hpos A B X Y W F₀ hAB hlaw hW hmono hw hf hx hy
  have hSu (n) : ∀ᵐ x ∂ν n, |S n x| ≤ U n :=
    (hb n).mono fun x h => (abs_add_le _ _).trans (h (X n x))
  refine score_cap μ V S U W P scores g e p m hp hp' hm (fun n => (hAB n).fst.add (hAB n).snd)
    hS hu hu₀ hW hP hWa hPm hscore hpass he he₀ hg₀ hi hg hl
    (fun z => by rw [hm']; exact (hlim z).2) hSu hVu h₄ hdiff (fun z => (hlim z).1) hc hw htail ?_
  refine split_uniform_integrability ν X Y p (by linarith) hmono hX (fun n => hY n 0) hS
    ?_ ?_ huiX huiY
  · intro n s z
    have hset : MeasurableSet {t : ℝ | z ≤ |t|} := measurableSet_le measurable_const continuous_abs.measurable
    have h := congrArg (fun μ : Measure ℝ => μ {t | z ≤ |t|}) (hfixed n s)
    rw [Measure.map_apply (hY n s) hset,Measure.map_apply (hY n 0) hset] at h
    exact congrArg ENNReal.toReal h
  intro n
  refine ⟨U n,(hb n).mono fun x h => ⟨?_,fun s => ?_⟩⟩
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans (h 0)
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans (h s)
end WindowMerge
