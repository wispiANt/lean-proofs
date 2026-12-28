module

public import Joined.WindowMerge.ProductJumpIntegration

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Interval

namespace WindowMerge

noncomputable section

attribute [local instance] startLettersMeasurable startLettersSingleton

set_option maxHeartbeats 1200000 in
/-- Insert one pre-mark triple into the full product, leaving the
other triples as the outer experiment. -/
theorem start_product_jump_visit {n : ℕ} (v : Fin (n+1) → Fin 3 → ℝ)
    (κ L R b u t : ℝ) (i : Fin (n+1))
    (A B : (Fin n → StartOneTriple) → ℝ → Fin 3 → ℝ) (W : ℝ → ℝ)
    (hLR : L ≤ R) (hκ : 0 ≤ κ) (hbu : b ≤ u)
    (hAB : Ioc b u ⊆ Ioc L R) (hBO : Ioc (b+t) (u+t) ⊆ Ioc L R)
    (hu : ∀ j, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v j) κ L R (e 0) (e 1) (e 2))
    (hA : ∀ z a, Measurable (fun s => A z s a))
    (hB : ∀ z a, Measurable (fun s => B z s a))
    (hW : Measurable W)
    (hI : ∀ z, ∀ a c d : Fin 3,
      IntervalIntegrable (fun s => W s*A z s a*(B z s c-B z s d)) volume b u) :
    let μ : Fin (n+1) → Measure StartOneTriple := fun j => startOneTripleMeasure (v j) κ L R
    let F (z : Fin n → StartOneTriple) (x : StartOneTriple) :=
      startJumpObservable
        (fun e => (Ioc b u).indicator
          (fun s => W s*A z s (e 1)*(B z s (e 0)-B z s (e 1))))
        (fun e => (Ioc (b+t) (u+t)).indicator
          (fun s => W (s-t)*A z (s-t) (e 0)*(B z (s-t) (e 2)-B z (s-t) (e 1)))) x
    let D (z : Fin n → StartOneTriple) (s : ℝ) := W s*((∑ e : StartLetters,
      κ*max (v i (e 0)-v i (e 1)) 0*(A z s (e 0)-A z s (e 1))*(B z s (e 1)-B z s (e 2))) /
      (Fintype.card StartLetters:ℝ))
    Integrable (fun p : StartOneTriple × (Fin n → StartOneTriple) => F p.2 p.1)
        ((μ i).prod (Measure.pi (fun j => μ (i.succAbove j)))) →
    Integrable (fun p : (Fin n → StartOneTriple) × ℝ => D p.1 p.2)
        ((Measure.pi (fun j => μ (i.succAbove j))).prod (volume.restrict (Ioc b u))) →
    (∫ x, F (fun j => x (i.succAbove j)) (x i) ∂Measure.pi μ) =
      ∫ s in b..u, ∫ z, D z s ∂Measure.pi (fun j => μ (i.succAbove j)) := by
  intro μ F D hF hD
  let ν := Measure.pi (fun j => μ (i.succAbove j))
  have (j : Fin (n+1)) : SigmaFinite (μ j) := inferInstanceAs
    (SigmaFinite (startOneTripleMeasure (v j) κ L R))
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => StartOneTriple) i
  change (∫ x, (fun p : StartOneTriple × (Fin n → StartOneTriple) => F p.2 p.1) (E x)
      ∂Measure.pi μ) = ∫ s in b..u, ∫ z, D z s ∂ν
  have hE : MeasurePreserving E (Measure.pi μ) ((μ i).prod ν) :=
    measurePreserving_piFinSuccAbove μ i
  let H (p : StartOneTriple × (Fin n → StartOneTriple)) := F p.2 p.1
  calc
    (∫ x, H (E x) ∂Measure.pi μ) = ∫ p, H p ∂(μ i).prod ν :=
      hE.integral_comp E.measurableEmbedding H
    _ = ∫ z, ∫ x, F z x ∂μ i ∂ν := integral_prod_symm H hF
    _ = _ := ?_
  have hinner (z : Fin n → StartOneTriple) : (∫ x, F z x ∂μ i) = ∫ s in b..u, D z s :=
    start_jump_translated_integral (v i) κ L R b u t (A z) (B z) W hLR hκ hbu
      (hA z) (hB z) hW hAB hBO (hu i) (hI z)
  simp_rw [hinner,intervalIntegral.integral_of_le hbu]
  exact integral_integral_swap hD

end
end WindowMerge
