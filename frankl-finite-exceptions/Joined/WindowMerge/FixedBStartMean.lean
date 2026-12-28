module

public import Joined.WindowMerge.StrictRightMarginal

@[expose] public section

open MeasureTheory Set

namespace WindowMerge

noncomputable section

attribute [local instance] startLettersMeasurable startLettersSingleton

/-- The mean of a fixed relative-time test on the B row is the
same at the left endpoint of the start clip and at any other
start in that clip. -/
theorem strict_B_relative_mean_eq
    (n : ℕ) (v : Fin n → Fin 3 → ℝ) (B : (Fin n → Fin 3) → ℝ)
    (κ L R b s t : ℝ) (hκ : 0 ≤ κ)
    (hu : ∀ i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2))
    (hb : L ≤ b) (hbs : b ≤ s) (hs : s ≤ R)
    (ht₁ : L-b ≤ t) (ht₂ : t ≤ R-s) :
    let μ := startTripleProduct n v κ L R
    (∫ x, B (fun i => startOneTripleBStrict b (x i) t) ∂μ) =
      ∫ x, B (fun i => startOneTripleBStrict s (x i) t) ∂μ := by
  dsimp only
  let μ := startTripleProduct n v κ L R
  let G (x : Unit → Fin n → Fin 3) := B (x ())
  have hG : Measurable G := (measurable_of_finite B).comp (measurable_pi_apply ())
  have he (u : ℝ) : Measurable (startPathBStrict (n := n) (fun _ : Unit => t) u) :=
    .of_eval fun _ => .of_eval fun i => (start_B_strict_measurable u t).comp (measurable_pi_apply i)
  have hm := strict_start_right_marginal n v (fun _ : Unit => t) κ L R b s hκ hu hb hbs hs
    (fun _ => ht₁) (fun _ => ht₂)
  have eq (u : ℝ) : (∫ x, B (fun i => startOneTripleBStrict u (x i) t) ∂μ) =
      ∫ y, G y ∂μ.map (startPathBStrict (fun _ : Unit => t) u) :=
    (integral_map (he u).aemeasurable hG.aestronglyMeasurable).symm
  rw [eq b,eq s,hm]

end
end WindowMerge
