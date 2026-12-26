module
public import PBase
public import PSize
@[expose] public section

namespace PSize
open KS KSLocal URect

theorem isolates_large {c : ℝ} (hc : 0 ≤ c) :
    ∃ δ > (0:ℝ), U.Typical c (fun n E => δ*n ≤ (Par.isoV E).card) := by
  have h := half_pos (rate_pos c 1)
  refine ⟨_,h,?_⟩
  intro z hz
  refine Usually.imp hc (root_law hc hz h 1) ?_
  intro n hn s a
  have eq : Par.isoV (U.net s) = active (root 1) (U.net s) := by
    ext i
    simp [Par.isoV,root,signal]
  dsimp only
  rw [eq]
  linarith [(abs_le.mp a).1]

theorem both {c : ℝ} (he : Real.exp 1 < c) : ∃ δ > (0:ℝ),
    U.Typical c (fun n E => δ*n ≤ (Par.isoV E).card ∧ δ*n ≤ (live (core E)).card) := by
  have hc := ((Real.exp_pos _).trans he).le
  obtain ⟨a,ha,h⟩ := isolates_large hc
  obtain ⟨b,hb,g⟩ := large he
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro z hz
  refine Usually.imp hc (U.Typical.both hc h g z hz) ?_
  rintro n hn s ⟨i,j⟩
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le).trans i,
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hn.le).trans j⟩

#print axioms both

end PSize
