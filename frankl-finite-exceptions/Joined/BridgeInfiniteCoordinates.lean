module

public import Mathlib.Probability.Independence.InfinitePi
public import Joined.BridgeRootError
public import Joined.BridgeWeightedInnovation

@[expose] public section

/-! A single independent Gaussian sequence supplies every finite path
and the joint law of the coupled row and vector. -/

open Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Diffuse

/-- A finite-coordinate integrand may be integrated either over its
rectangle or over the full independent sequence. -/
theorem bridge_lintegral_infinitePi (μ : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (S : Finset ℕ) (f : (ℕ → ℝ) → ℝ≥0∞) (hf : Measurable f) (w : ℕ → ℝ)
    (h : ∀ x y : ℕ → ℝ, (∀ i ∈ S, x i = y i) → f x = f y) :
    (∫⁻ x, f x ∂Measure.infinitePi μ) = (∫⋯∫⁻_S, f ∂μ) w := by
  let g (x : S → ℝ) := f (updateFinset w S x)
  have hg : Measurable g := hf.comp measurable_updateFinset
  have he (x : ℕ → ℝ) : f x = g (S.restrict x) := by
    apply h
    intro i hi
    change x i = updateFinset w S (S.restrict x) i
    rw [Function.updateFinset,dite_eq_left hi]
    rfl
  simp_rw [he]
  exact lintegral_restrict_infinitePi μ hg

private theorem infinite_first_gaussian (n : ℕ) :
    (Measure.infinitePi gams).map (fun w (i : Fin n) => w i.val) =
      Measure.pi (fun _ : Fin n => gam) := by
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]

def bridgeGaussianVector (n : ℕ) (hn : 1 ≤ n) (w : ℕ → ℝ) : Vec n :=
  giso n hn (WithLp.toLp 2 (fun i : Fin n => w i.val))

theorem bridgeGaussianVector_law (n : ℕ) (hn : 1 ≤ n) :
    MeasurePreserving (bridgeGaussianVector n hn) (Measure.infinitePi gams) (stdGaussian (Vec n)) := by
  refine ⟨by unfold bridgeGaussianVector; fun_prop,?_⟩
  let f (w : ℕ → ℝ) (i : Fin n) := w i.val
  have hf : Measurable f := by fun_prop
  have hLp : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → Vec n) := by fun_prop
  have hg : Measurable (giso n hn) := (giso n hn).continuous.measurable
  change (Measure.infinitePi gams).map ((giso n hn) ∘ (WithLp.toLp 2) ∘ f) = _
  rw [show (giso n hn : Vec n → Vec n) ∘ (WithLp.toLp 2) ∘ f =
      (giso n hn) ∘ ((WithLp.toLp 2) ∘ f) by rfl,
    ← Measure.map_map hg (hLp.comp hf), ← Measure.map_map hLp hf,
    infinite_first_gaussian,map_pi_eq_stdGaussian,stdGaussian_map]

end Diffuse
