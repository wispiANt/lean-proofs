module

public import Joined.WindowMerge.ActualStartCutoffIBP

@[expose] public section

open Set MeasureTheory
open scoped Interval BigOperators

namespace WindowMerge

noncomputable section

attribute [local instance] startLettersMeasurable startLettersSingleton

open scoped Classical in
/-- Conditional on all other triples, the actual jump selected by
the random A cutoff has the signed mixed-kernel integral. -/
theorem actual_cutoff_jump_kernel {n : ℕ} (i : Fin (n+1))
    (v : Fin (n+1) → Fin 3 → ℝ) (κ L R b u t : ℝ)
    (A : (Fin (n+1) → Fin 3) → Prop) (B : (Fin (n+1) → Fin 3) → ℝ)
    (W : ℝ → ℝ) (hLR : L ≤ R) (hκ : 0 ≤ κ) (hbu : b ≤ u)
    (hAB : Ioc b u ⊆ Ioc L R) (hBO : Ioc (b+t) (u+t) ⊆ Ioc L R)
    (hu : ∀ j, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v j) κ L R (e 0) (e 1) (e 2))
    (hW : Measurable W) :
    let μ : Fin (n+1) → Measure StartOneTriple := fun j => startOneTripleMeasure (v j) κ L R
    let ν := Measure.pi (fun j => μ (i.succAbove j))
    let F (y : Fin (n+1) → Fin 3) : ℝ := if A y then 1 else 0
    let U z := startATestInSlot i F z
    let V z := startBTestInSlot i B z t
    let G (z : Fin n → StartOneTriple) (x : StartOneTriple) :=
      startJumpObservable
        (fun e => (Ioc b u).indicator (fun r => W r*U z r (e 1)*(V z r (e 0)-V z r (e 1))))
        (fun e => (Ioc (b+t) (u+t)).indicator
          (fun r => W (r-t)*U z (r-t) (e 0)*(V z (r-t) (e 2)-V z (r-t) (e 1)))) x
    let D (z : Fin n → StartOneTriple) (s : ℝ) := W s*((∑ e : StartLetters,
      κ*max (v i (e 0)-v i (e 1)) 0*(U z s (e 0)-U z s (e 1))*(V z s (e 1)-V z s (e 2))) /
      (Fintype.card StartLetters:ℝ))
    (∀ᵐ x ∂Measure.pi μ, Antitone (fun s => A (fun j => startOneTripleAStrict (x j) s))) →
    (∀ z a, Measurable (fun s => U z s a)) →
    (∀ z a, Measurable (fun s => V z s a)) →
    (∀ z, ∀ a c d : Fin 3, IntervalIntegrable (fun s => W s*U z s a*(V z s c-V z s d)) volume b u) →
    Integrable (fun p : StartOneTriple × (Fin n → StartOneTriple) => G p.2 p.1) ((μ i).prod ν) →
    Integrable (fun p : (Fin n → StartOneTriple) × ℝ => D p.1 p.2)
      (ν.prod (volume.restrict (Ioc b u))) →
    (∫ x, (let s := mergeRelativeMarkTime t (x i)
      if (x i).2.1 ≠ 0 ∧ s ∈ Ioc b u ∧ s < actualStartCutoff A x b u
        then W s*startBJumpValue x B t i else 0) ∂Measure.pi μ) =
      ∫ s in b..u, ∫ z, D z s ∂ν := by
  intro μ ν F U V G D hA hU hV hI hG hD
  have h := start_product_jump_visit v κ L R b u t i U V W hLR hκ hbu hAB hBO hu hU hV hW hI hG hD
  have he := actual_start_jump_cutoff_term_ae i v κ L R A B W b u t hA
  have he' : (fun x => G (fun j => x (i.succAbove j)) (x i)) =ᵐ[Measure.pi μ]
      (fun x => let s := mergeRelativeMarkTime t (x i)
        if (x i).2.1 ≠ 0 ∧ s ∈ Ioc b u ∧ s < actualStartCutoff A x b u then
          W s*startBJumpValue x B t i else 0) := he
  exact (integral_congr_ae he'.symm).trans h

end
end WindowMerge
