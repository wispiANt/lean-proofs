module

public import Joined.G4Half.Half
public import Joined.G4Half.Iso
public import Joined.Recover.LogWidthEnlarge

@[expose] public section

open Finset Diffuse MeasureTheory ProbabilityTheory
open scoped Pointwise

namespace Window.Recover

/-- The perpendicular enlargement in §9(3). -/
noncomputable def transverseBall {n : ℕ} (u : Vec n) (d : ℝ) : Set (Vec n) :=
  {z | inner ℝ u z = 0} ∩ Metric.closedBall 0 d

theorem transverseBall_compact {n : ℕ} (u : Vec n) (d : ℝ) :
    IsCompact (transverseBall u d) := by
  have h : IsClosed {z | inner ℝ u z = 0} := isClosed_eq (by fun_prop) continuous_const
  rw [transverseBall,Set.inter_comm]
  exact (isCompact_closedBall 0 d).inter_right h

/-- Apply C50 Theorem 4 to the actual nearest points of the closed
perpendicular enlargement. -/
theorem log_width_enlarged_mass {a : Parameters} {D : Family a.n}
    (ha : a.Valid) (hu : 0 ≤ a.u) (hShift : Shifted D) (hAdm : Admissible a D)
    {σ : ℝ} (hσ : 0 < σ) (error : ℕ → ℝ) (m : ℕ) {d R : ℝ} (hR : 0 < R)
    (hp : ∀ j, 0 < j → j < a.n →
      (a.r : ℝ)*R + (a.r : ℝ)*d*‖unitPrefix a.n j -
        inner ℝ (unitPrefix a.n m) (unitPrefix a.n j) • unitPrefix a.n m‖ ≤
      ((a.t : ℝ)+(a.u : ℝ)*j/a.n-(a.r : ℝ)*error j)/(σ*‖prefixVec a.n j‖)) :
    (stdGaussian (Vec a.n)).real (logWidthCarrier a D σ error+transverseBall (unitPrefix a.n m) d)
      ≤ HalfBound.Phi (-R) := by
  let E := logWidthCarrier a D σ error+transverseBall (unitPrefix a.n m) d
  have hE : IsClosed E :=
    (logWidthCarrier_closed a D σ error).add_right_of_isCompact (transverseBall_compact _ _)
  by_cases hNon : E.Nonempty
  · apply HalfBound.half_bound_dist (ha.1.trans' (by decide : 2 ≤ 3)) hE hR
    intro x hx
    choose y hy hdist using fun i => hE.exists_infDist_eq_dist hNon (x i)
    have he (i : Fin a.r) : ∃ g ∈ logWidthCarrier a D σ error, ∃ e ∈
        transverseBall (unitPrefix a.n m) d, y i = g+e := by
      obtain ⟨g,hg,e,he,hye⟩ := Set.mem_add.mp (hy i)
      exact ⟨g,hg,e,he,hye.symm⟩
    choose g hg e he hge using he
    have h := log_width_sum_distances ha hu hShift hAdm hσ error m hp x g e hx hg
      (fun i => ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using (he i).2,(he i).1⟩)
    have heq (i : Fin a.r) : Metric.infDist (x i) E = ‖x i-(g i+e i)‖ := by
      rw [hdist i,hge i,dist_eq_norm]
    simpa only [heq] using h
  · have he : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hNon
    change (stdGaussian (Vec a.n)).real E ≤ HalfBound.Phi (-R)
    rw [he,measureReal_empty]
    exact (HalfBound.Phi_pos _).le

end Window.Recover
