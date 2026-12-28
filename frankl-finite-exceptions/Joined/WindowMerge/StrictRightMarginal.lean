module

public import Joined.WindowMerge.StrictStartPath

@[expose] public section

open MeasureTheory Set

namespace WindowMerge

noncomputable section

attribute [local instance] startLettersMeasurable startLettersSingleton

/-- The full relative B path in the chronological convention
has the same law at both starts when the clip fits inside the
mark interval. -/
theorem strict_start_right_marginal {T : Type*}
    (n : ℕ) (v : Fin n → Fin 3 → ℝ) (r : T → ℝ) (κ L R lo hi : ℝ)
    (hκ : 0 ≤ κ)
    (hu : ∀ i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2))
    (hL : L ≤ lo) (hlohi : lo ≤ hi) (hR : hi ≤ R)
    (hLBO : ∀ i, L-lo ≤ r i) (hRBO : ∀ i, r i ≤ R-hi) :
    let μ := startTripleProduct n v κ L R
    μ.map (startPathBStrict r hi) = μ.map (startPathBStrict r lo) := by
  dsimp only
  let μ := startTripleProduct n v κ L R
  have he (z : ℝ) : μ.map (startPathBStrict r z) = μ.map (startPathB r z) := by
    have h := strict_start_joint_path_law_eq n v (fun _ : Unit => lo) r κ L R z
      (hL.trans (hlohi.trans hR)) hκ hu
    let A := startPathA (n := n) (fun _ : Unit => lo)
    let A' := startPathAStrict (n := n) (fun _ : Unit => lo)
    let B := startPathB (n := n) r z
    let B' := startPathBStrict (n := n) r z
    have hA : Measurable A := .of_eval fun j => .of_eval fun i =>
      (start_triple_A_measurable lo).comp (measurable_pi_apply i)
    have hB : Measurable B := .of_eval fun j => .of_eval fun i =>
      (start_triple_B_measurable z (r j)).comp (measurable_pi_apply i)
    have hA' : Measurable A' := .of_eval fun j => .of_eval fun i =>
      (start_A_strict_measurable lo).comp (measurable_pi_apply i)
    have hB' : Measurable B' := .of_eval fun j => .of_eval fun i =>
      (start_B_strict_measurable z (r j)).comp (measurable_pi_apply i)
    have hd := congrArg (fun M => Measure.map Prod.snd M) h
    rw [Measure.map_map measurable_snd (hA'.prodMk hB'),
      Measure.map_map measurable_snd (hA.prodMk hB)] at hd
    exact hd
  exact (he hi).trans ((continuous_start_path_right_marginal n v r κ L R lo hi hκ hu
    hL hlohi hR hLBO hRBO).trans (he lo).symm)

end
end WindowMerge
