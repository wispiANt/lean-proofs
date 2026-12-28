module

public import Joined.G4Half.HeatCont
public import Joined.G4Half.Normal
public import Joined.PriceNoiseDensity

@[expose] public section

/-! The score `V = probit (E f(x + √s G))`: derivatives and the equation
`2 V_s = Δ V - V |∇V|²`. -/

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology
open scoped RealInnerProductSpace ENNReal

open Diffuse.PriceNoise

namespace HalfBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The score. -/
noncomputable def V (f : E → ℝ) (s : ℝ) (x : E) : ℝ := probit (heat f s x)

/-- First directional derivative of the score. -/
noncomputable def G (f : E → ℝ) (s : ℝ) (x v : E) : ℝ := D1 f s x v / phi (V f s x)

/-- Second directional derivative of the score. -/
noncomputable def V2 (f : E → ℝ) (s : ℝ) (x v : E) : ℝ :=
  D2 f s x v / phi (V f s x) + V f s x * G f s x v ^ 2

variable {f : E → ℝ}

lemma hasDerivAt_V (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) (h1 : ∀ y, f y ≤ 1)
    {s : ℝ} (hs : 0 < s) (hp : ∀ x, 0 < heat f s x) (hp1 : ∀ x, heat f s x < 1) (x v : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ V f s (x + t • v)) (G f s (x + t • v) v) t :=
  hasDerivAt_probit_comp (hasDerivAt_heat hf h0 h1 hs x v t) (hp _) (hp1 _)

lemma hasDerivAt_G (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) (h1 : ∀ y, f y ≤ 1)
    {s : ℝ} (hs : 0 < s) (hp : ∀ x, 0 < heat f s x) (hp1 : ∀ x, heat f s x < 1) (x v : E) :
    HasDerivAt (fun t : ℝ ↦ G f s (x + t • v) v) (V2 f s x v) 0 := by
  have := hasDerivAt_probit_comp2 (F := fun t : ℝ ↦ heat f s (x + t • v))
    (F1 := fun t : ℝ ↦ D1 f s (x + t • v) v) (t := 0)
    (hasDerivAt_heat hf h0 h1 hs x v 0) (hasDerivAt_D1 hf h0 h1 hs x v) (hp _) (hp1 _)
  refine this.congr_deriv ?_
  simp [V2, G, V]

lemma hasDerivAt_V_time (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) (h1 : ∀ y, f y ≤ 1)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {s : ℝ} (hs : 0 < s) {x : E} (hp : 0 < heat f s x) (hp1 : heat f s x < 1) :
    HasDerivAt (fun s ↦ V f s x)
      ((∑ j, V2 f s x (b j) - V f s x * ∑ j, G f s x (b j) ^ 2) / 2) s := by
  refine (hasDerivAt_probit_comp (hasDerivAt_heat_time hf h0 h1 b hs x) hp hp1).congr_deriv ?_
  simp only [V2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  rw [show probit (heat f s x) = V f s x from rfl]
  ring

lemma G_add (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) (h1 : ∀ y, f y ≤ 1)
    {s : ℝ} (hs : 0 < s) (x v w : E) : G f s x (v + w) = G f s x v + G f s x w := by
  unfold G; rw [D1_add hf h0 h1 hs, add_div]

lemma G_smul (s : ℝ) (x v : E) (c : ℝ) : G f s x (c • v) = c * G f s x v := by
  unfold G; rw [D1_smul, mul_div_assoc]

@[simp] lemma G_zero (s : ℝ) (x : E) : G f s x 0 = 0 := by simpa using G_smul (f := f) s x 0 0

lemma V2_smul (s : ℝ) (x v : E) (c : ℝ) : V2 f s x (c • v) = c ^ 2 * V2 f s x v := by
  unfold V2; rw [D2_smul, G_smul]; ring

end HalfBound
