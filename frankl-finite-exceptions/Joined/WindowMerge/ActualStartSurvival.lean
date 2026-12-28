module

public import Joined.WindowMerge.StrictCutoffSurvival
public import Joined.WindowMerge.StrictStartPath

@[expose] public section

open Finset Set

namespace WindowMerge

noncomputable section

attribute [local instance] startLettersMeasurable startLettersSingleton

/-- At an interior start, the actual A cutoff survives strictly
precisely when its post-mark state passes. -/
theorem actual_A_post_mark_survival {n : ℕ} (x : Fin n → StartOneTriple)
    (F : (Fin n → Fin 3) → Prop) (b u s : ℝ) (hs : s ∈ Ico b u)
    (hF : Antitone (fun z => F (fun i => startOneTripleAStrict (x i) z))) :
    s < parentClipCutoff (fun z => F (fun i => startOneTripleAStrict (x i) z)) b u ↔
      F (fun i => startOneTripleA (x i) s) := by
  classical
  let state (S : Finset (Fin n)) (i : Fin n) :=
    if (x i).2.1 = tripleSecond ∧ i ∈ S then (x i).1 tripleSecond else (x i).1 tripleFirst
  have hbefore (z : ℝ) : state (univ.filter (fun i => (x i).2.2 < z)) =
      (fun i => startOneTripleAStrict (x i) z) := by
    funext i
    simp [state,startOneTripleAStrict]
  have hafter (z : ℝ) : state (univ.filter (fun i => (x i).2.2 ≤ z)) =
      (fun i => startOneTripleA (x i) z) := by
    funext i
    simp [state,startOneTripleA]
  have hmono : Antitone (fun z => F (state (univ.filter (fun i => (x i).2.2 < z)))) := by
    simpa only [hbefore] using hF
  simpa only [hbefore,hafter] using
    finite_strict_weak_cutoff (fun i => (x i).2.2) (fun S => F (state S)) b u s hs hmono

end
end WindowMerge
