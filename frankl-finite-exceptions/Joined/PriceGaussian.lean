module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Joined.PriceDual

@[expose] public section

/-! Step 1 of the price theorem for a finite type law and standard Gaussian. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

noncomputable section

namespace Diffuse

universe uPrice

variable {T : Type uPrice} [Fintype T] [MeasurableSpace T] [DiscreteMeasurableSpace T]
variable {q N : ℕ}

def probabilityVector {q : ℕ} (π : Fin q → ℝ) : Prop :=
  (∀ j, 0 ≤ π j) ∧ ∑ j, π j = 1

def priceMass {T : Type uPrice} [Fintype T] {N : ℕ}
    (π₀ : PMF T) (E : T → Set (Vec N)) : ℝ :=
  ∑ τ, (π₀ τ).toReal * (stdGaussian (Vec N) (E τ)).toReal

def priceMeasure (π₀ : PMF T) (N : ℕ) : Measure (T × Vec N) :=
  π₀.toMeasure.prod (stdGaussian (Vec N))

instance (π₀ : PMF T) : IsProbabilityMeasure (priceMeasure π₀ N) := by
  unfold priceMeasure
  infer_instance

private theorem measurable_price_carrier (E : T → Set (Vec N))
    (hE : ∀ τ, MeasurableSet (E τ)) : MeasurableSet {x : T × Vec N | x.2 ∈ E x.1} := by
  classical
  have h : {x : T × Vec N | x.2 ∈ E x.1} = ⋃ τ, ({τ} : Set T) ×ˢ E τ := by
    ext x
    simp
  rw [h]
  exact MeasurableSet.iUnion fun τ => (measurableSet_singleton τ).prod (hE τ)

private theorem priceMeasure_real_carrier (π₀ : PMF T) (E : T → Set (Vec N))
    (hE : ∀ τ, MeasurableSet (E τ)) :
    (priceMeasure π₀ N).real {x | x.2 ∈ E x.1} = priceMass π₀ E := by
  rw [measureReal_def, priceMeasure, Measure.prod_apply (measurable_price_carrier E hE),
    lintegral_fintype, priceMass, ENNReal.toReal_sum]
  · change (∑ τ, ((stdGaussian (Vec N) (E τ)) * π₀.toMeasure {τ}).toReal) = _
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), ENNReal.toReal_mul, mul_comm]
  · intro τ _
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

omit [Fintype T] [MeasurableSpace T] [DiscreteMeasurableSpace T] in
private theorem price_score_measurable (a : T → Fin q → ℝ) (p : Fin q → ℝ)
    (v : Vec N) (τ : T) (u : ℝ) :
    MeasurableSet {g : Vec N | u ≤ (∑ j, p j * a τ j) + inner ℝ v g} := by
  exact measurableSet_le measurable_const
    (measurable_const.add ((innerSL ℝ v).continuous.measurable))

omit [Fintype T] [DiscreteMeasurableSpace T] in
private theorem priceScore_representative {μ : Measure (T × Vec N)}
    (a : T → Fin q → ℝ) (s : Fin q → Lp ℝ 2 μ) (g : Fin N → Lp ℝ 2 μ)
    (hs : ∀ j, s j =ᵐ[μ] fun x => a x.1 j) (hg : ∀ k, g k =ᵐ[μ] fun x => x.2 k)
    (p : Fin q → ℝ) (v : Vec N) :
    priceScoreL2 s g p v =ᵐ[μ] fun x => (∑ j, p j * a x.1 j) + inner ℝ v x.2 := by
  have h₁ := (Lp.coeFn_finsetSum Finset.univ (fun j => p j • s j)).trans
    (eventuallyEq_sum fun j _ => Lp.coeFn_smul (p j) (s j))
  have h₂ := (Lp.coeFn_finsetSum Finset.univ (fun k => v k • g k)).trans
    (eventuallyEq_sum fun k _ => Lp.coeFn_smul (v k) (g k))
  have hs' := ae_all_iff.mpr hs
  have hg' := ae_all_iff.mpr hg
  unfold priceScoreL2
  filter_upwards [h₁, h₂, hs', hg', Lp.coeFn_add (∑ j, p j • s j) (∑ k, v k • g k)]
    with x hx₁ hx₂ hxs hxg hx
  rw [hx]
  change ((∑ j, p j • s j) : Lp ℝ 2 μ) x + ((∑ k, v k • g k) : Lp ℝ 2 μ) x = _
  rw [hx₁, hx₂, PiLp.inner_apply]
  simp [Pi.smul_apply, Finset.sum_apply, hxs, hxg, mul_comm]

omit [Fintype T] [DiscreteMeasurableSpace T] in
private theorem price_inner_eq_integral {μ : Measure (T × Vec N)}
    (s h : Lp ℝ 2 μ) (f : T × Vec N → ℝ) (hf : s =ᵐ[μ] f) :
    inner ℝ s h = ∫ x, f x * h x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  simp [hx, mul_comm]

/-- Gaussian price duality with the original mass and score normalizations.
The density branch retains the original cap and the full zero mean. -/
theorem price_dual_gaussian (π₀ : PMF T) (a : T → Fin q → ℝ) (E : T → Set (Vec N))
    (H A η : ℝ) (hH : 0 < H) (hη : 0 < η) (hN : 0 < N)
    (ha : ∀ τ j, |a τ j| ≤ A) (hE : ∀ τ, MeasurableSet (E τ)) :
    (∃ h : Lp ℝ 2 (priceMeasure π₀ N),
      (∀ᵐ x ∂priceMeasure π₀ N, 0 ≤ h x ∧ h x ≤ H) ∧
      (∫ x, h x ∂priceMeasure π₀ N) = 1 ∧
      h =ᵐ[(priceMeasure π₀ N).restrict {x | x.2 ∈ E x.1}ᶜ] 0 ∧
      (∀ j, 2 * η ≤ ∫ x, a x.1 j * h x ∂priceMeasure π₀ N) ∧
      ∀ k : Fin N, (∫ x, x.2 k * h x ∂priceMeasure π₀ N) = 0) ∨
    (if q = 0 then
      ∃ v : Vec N, ‖v‖ = 1 ∧
        priceMass π₀ (fun τ => E τ ∩ {g | 0 ≤ inner ℝ v g}) ≤ 1 / H
    else
      ∃ (π : Fin q → ℝ) (v : Vec N), probabilityVector π ∧
        priceMass π₀ (fun τ => E τ ∩
          {g | 2 * η ≤ (∑ j, π j * a τ j) + inner ℝ v g}) ≤ 1 / H) := by
  let μ := priceMeasure π₀ N
  let E' : Set (T × Vec N) := {x | x.2 ∈ E x.1}
  have hs (j : Fin q) : MemLp (fun x : T × Vec N => a x.1 j) 2 μ :=
    MemLp.of_bound (((Measurable.of_discrete (f := fun t : T => a t j)).comp measurable_fst).aestronglyMeasurable)
      A (ae_of_all _ fun x => ha x.1 j)
  have hg (k : Fin N) : MemLp (fun x : T × Vec N => x.2 k) 2 μ :=
    (IsGaussian.memLp_dual (stdGaussian (Vec N)) (EuclideanSpace.proj k) 2
      (by simp)).comp_measurePreserving measurePreserving_snd
  let s (j : Fin q) := (hs j).toLp _
  let g (k : Fin N) := (hg k).toLp _
  have hs' (j : Fin q) : s j =ᵐ[μ] fun x => a x.1 j := (hs j).coeFn_toLp
  have hg' (k : Fin N) : g k =ᵐ[μ] fun x => x.2 k := (hg k).coeFn_toLp
  have mass (p : Fin q → ℝ) (v : Vec N) (u : ℝ) :
      priceMass π₀ (fun τ => E τ ∩ {y | u ≤ (∑ j, p j * a τ j) + inner ℝ v y}) =
        μ.real (E' ∩ {x | u ≤ priceScoreL2 s g p v x}) := by
    rw [← priceMeasure_real_carrier _ _ (fun τ => (hE τ).inter
      (price_score_measurable a p v τ u))]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [priceScore_representative a s g hs' hg' p v] with x hx
    simp [E', hx]
  rcases price_dual_L2 hN s g E' (measurable_price_carrier E hE) H η hH hη with
    ⟨h, hh, htar⟩ | ⟨hq, v, hv, hm⟩ | ⟨hq, p, v, hp, hp₁, hm⟩
  · left
    refine ⟨h, hh.1, hh.2.1, hh.2.2, fun j => ?_, fun k => ?_⟩
    · rw [← price_inner_eq_integral (s j) h _ (hs' j)]
      exact htar.1 j
    · rw [← price_inner_eq_integral (g k) h _ (hg' k)]
      have hk := congrArg (fun y : Vec N => y k) htar.2
      simpa [priceMomentMap] using hk
  · right
    rw [ite_eq_left hq]
    refine ⟨v, hv, ?_⟩
    simpa using (mass 0 v 0).le.trans hm
  · right
    rw [ite_eq_right hq.ne']
    exact ⟨p, v, ⟨hp, hp₁⟩, (mass p v (2 * η)).le.trans hm⟩

end Diffuse
