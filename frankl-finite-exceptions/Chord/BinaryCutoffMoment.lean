module

public import Chord.RoundingComparison
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

/-! A coordinate split for a cutoff on a sum of zero-one variables.
The mark need not be determined by the binary variable. -/

open MeasureTheory

namespace Chord

theorem integral_mark_at_binary_cutoff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (r f : Ω → ℝ) (hr : Measurable r) (hf : Integrable f P)
    (hr01 : ∀ x, r x ∈ ({0,1} : Set ℝ))
    {v : ℝ}
    (hf₀ : (∫ x in {x | r x = 0}, f x ∂P) = v)
    (hf₁ : (∫ x in {x | r x = 1}, f x ∂P) = -v)
    (i : Fin (n + 1)) (k : ℝ) :
    (∫ y in {y : Fin (n+1) → Ω | ∑ j, r (y j) ≤ k}, f (y i)
        ∂Measure.pi (fun _ : Fin (n+1) => P)) =
      v * ((Measure.pi (fun _ : Fin n => P)).real {y | ∑ j, r (y j) ≤ k} -
        (Measure.pi (fun _ : Fin n => P)).real {y | 1 + ∑ j, r (y j) ≤ k}) := by
  let Q := Measure.pi (fun _ : Fin n => P)
  let A := {y : Fin (n+1) → Ω | ∑ j, r (y j) ≤ k}
  let B := {p : Ω × (Fin n → Ω) | r p.1 + ∑ j, r (p.2 j) ≤ k}
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Ω) i
  have he : MeasurePreserving e (Measure.pi (fun _ : Fin (n+1) => P)) (P.prod Q) :=
    measurePreserving_piFinSuccAbove _ i
  have hsum (d : ℕ) : Measurable (fun y : Fin d → Ω => ∑ j, r (y j)) :=
    Finset.measurable_sum _ fun j _ => hr.comp (measurable_pi_apply j)
  have hA : MeasurableSet A := measurableSet_le (hsum _) measurable_const
  have hB : MeasurableSet B := measurableSet_le
    ((hr.comp measurable_fst).add ((hsum _).comp measurable_snd)) measurable_const
  have hpre (y : Fin (n+1) → Ω) : e y ∈ B ↔ y ∈ A := by
    change r (y i) + ∑ j : Fin n, r (y (i.succAbove j)) ≤ k ↔ _
    exact (congrArg (· ≤ k) (Fin.sum_univ_succAbove (fun j => r (y j)) i).symm).to_iff
  let g := B.indicator (fun p => f p.1)
  have hcomp (y : Fin (n+1) → Ω) : A.indicator (fun z => f (z i)) y = g (e y) := by
    change _ = B.indicator (fun p => f p.1) (e y)
    by_cases h : y ∈ A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hpre y).2 h)]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem ((hpre y).not.mpr h)]
  change (∫ y in A, f (y i) ∂Measure.pi (fun _ : Fin (n+1) => P)) = _
  rw [← integral_indicator hA]
  simp_rw [hcomp]
  rw [he.integral_comp' g, integral_prod_symm g ((hf.comp_fst Q).indicator hB)]
  let C₀ := {y : Fin n → Ω | ∑ j, r (y j) ≤ k}
  let C₁ := {y : Fin n → Ω | 1 + ∑ j, r (y j) ≤ k}
  have hC₀ : MeasurableSet C₀ := measurableSet_le (hsum _) measurable_const
  have hC₁ : MeasurableSet C₁ := measurableSet_le (measurable_const.add (hsum _)) measurable_const
  have hr₀ : MeasurableSet {x | r x = 0} := hr (measurableSet_singleton 0)
  have hr₁ : MeasurableSet {x | r x = 1} := hr (measurableSet_singleton 1)
  have hsplit (y : Fin n → Ω) :
      (∫ x, g (x,y) ∂P) =
        C₀.indicator (fun _ => v) y + C₁.indicator (fun _ => -v) y := by
    have hin (x : Ω) :
        g (x,y) =
          {z | r z = 0}.indicator f x * C₀.indicator (1 : (Fin n → Ω) → ℝ) y +
          {z | r z = 1}.indicator f x * C₁.indicator (1 : (Fin n → Ω) → ℝ) y := by
      change B.indicator (fun p => f p.1) (x,y) = _
      have hz : (x,y) ∈ B ↔ r x + ∑ j, r (y j) ≤ k := Iff.rfl
      rcases hr01 x with h | h
      · have h₀ : r x = 0 := h
        have hz' : (x,y) ∈ B ↔ y ∈ C₀ := by simpa only [C₀, Set.mem_ofPred_eq, h₀, zero_add] using hz
        by_cases hc : y ∈ C₀ <;> simp [Set.indicator, hz', h₀, hc]
      · have h₁ : r x = 1 := h
        have hz' : (x,y) ∈ B ↔ y ∈ C₁ := by simpa only [C₁, Set.mem_ofPred_eq, h₁] using hz
        by_cases hc : y ∈ C₁ <;> simp [Set.indicator, hz', h₁, hc]
    simp_rw [hin]
    rw [integral_add ((hf.indicator hr₀).mul_const _) ((hf.indicator hr₁).mul_const _),
      integral_mul_const, integral_mul_const, integral_indicator hr₀, integral_indicator hr₁,
      hf₀, hf₁]
    by_cases h₀ : y ∈ C₀ <;> by_cases h₁ : y ∈ C₁ <;> simp [h₀, h₁]
  simp_rw [hsplit]
  rw [integral_add ((integrable_const _).indicator hC₀) ((integrable_const _).indicator hC₁),
    integral_indicator_const _ hC₀, integral_indicator_const _ hC₁]
  change Q.real C₀ * v + Q.real C₁ * (-v) = v * (Q.real C₀ - Q.real C₁)
  ring

end Chord
