module

public import SeparableBalls

@[expose] public section
noncomputable section
namespace SeparableBalls
open MeasureTheory
/-- Bezdek and Lángi, Conjecture 3. -/
theorem conjectureThree (d N : ℕ) (hd : 3 ≤ d) (hd' : d ≤ 41) (hN : 1 < N)
    (c : Fin N → Space d) (hc : totallySeparable c) (u : Space d) (hu : ‖u‖ = 1) :
    volume (ballHull (fun i : Fin N => (2 * (i.val : ℝ)) • u)) ≤
      volume (ballHull c) := by
  obtain ⟨L,hL⟩ := frame_exists hd u hu
  change axis L = u at hL
  subst u
  rw [hull_eq, hull_eq]
  apply (ENNReal.toReal_le_toReal (body_compact (centers_compact _ _)).measure_lt_top.ne
    (body_compact (centers_compact _ _)).measure_lt_top.ne).mp
  change volume.real _ ≤ volume.real _
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  rw [rod_centers L hN, rod_volume L (by linarith)]
  have : NeZero N := ⟨by omega⟩
  simpa using lower c hd hc Finset.univ Finset.univ_nonempty

end SeparableBalls
