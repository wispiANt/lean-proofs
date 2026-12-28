module

public import Joined.G4Halfspace
public import Joined.G4WindowSetup
public import Joined.GaussianMonotone

@[expose] public section

/-! Near-half Gaussian carriers in the no-ends setting admit monotone,
centered approximating directions. -/

open Filter Set MeasureTheory ProbabilityTheory Finset
open scoped Topology RealInnerProductSpace symmDiff

noncomputable section

namespace Diffuse

theorem G4_carrier_isClosed (C : ℝ) (a : Window.Parameters) (D : Window.Family a.n) :
    IsClosed (g4Carrier C a D) := by
  have hE := gaussianSection_isClosed D a.p (g4Sigma a) (g4Error C a)
  have hB : IsCompact (g4Ball a) := by
    change IsCompact ((endPrefixSpan a.n (a.r*g4Resolution a) : Set (Vec a.n)) ∩
      {x | ‖x‖ ≤ 1})
    have he : {x : Vec a.n | ‖x‖ ≤ 1} = Metric.closedBall 0 1 := by
      ext x
      simp [Metric.mem_closedBall,dist_zero_right]
    rw [he,Set.inter_comm]
    exact (isCompact_closedBall _ _).inter_right (Submodule.closed_of_finiteDimensional _)
  exact enlargedSection_isClosed _ _ _ hE hB

theorem G4_mono_carrier_halfspace (s : Window.Sequence) (hs : s.Base) (C : ℝ) (hC : 0 ≤ C)
    (hLam : Tendsto (fun i => (s.params i).lam) atTop atTop)
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 < δ i) (hδlim : Tendsto δ atTop (𝓝 0))
    (hLower : ∀ᶠ i in atTop, let a := s.params i
      1/2-δ i ≤ (stdGaussian (Vec a.n)).real (g4Carrier C a (s.family i))) :
    ∃ v : (i : ℕ) → Vec (s.params i).n,
      (∀ᶠ i in atTop, ‖v i‖ = 1 ∧ Monotone (v i).ofLp ∧ ∑ j, v i j = 0) ∧
      Tendsto (fun i => let a := s.params i
        (stdGaussian (Vec a.n)).real
          (g4Carrier C a (s.family i) ∆ {x | 0 < ⟪v i,x⟫})) atTop (𝓝 0) := by
  obtain ⟨K,α,ε,hK,hα,hε,hstab⟩ := gaussian_near_half_fixed_sizes
  have hgood := hδlim.eventually (gt_mem_nhds hε)
  let Q (i : ℕ) (v : Vec (s.params i).n) : Prop :=
    let a := s.params i
    ‖v‖ = 1 ∧ Monotone v.ofLp ∧ (∑ j, v j) = 0 ∧
      (stdGaussian (Vec a.n)).real (g4Carrier C a (s.family i) ∆ {x | 0 < ⟪v,x⟫}) ≤ K*(δ i)^α
  have hQ : ∀ᶠ i in atTop, ∃ v, Q i v := by
    filter_upwards [hgood,hLower,hs.2.1.eventually_ge_atTop 6,
      G4_carrier_excludes_zero s hs C hC hLam,G4_sigma_bounds s hs] with i hdi hl hr hz hσ
    let a := s.params i
    let A := g4Carrier C a (s.family i)
    obtain ⟨v,hv,herr,hdir⟩ := hstab a.n a.r A hr (G4_carrier_isClosed C a _).measurableSet
      hz (δ i) (hδ i) hdi.le hl
    have hn : 0 < a.n := by
      have hvalid : a.Valid := (hs.1 i).1
      exact Nat.zero_lt_one.trans_le (hvalid.2.1.trans ((Nat.le_add_right _ _).trans hvalid.2.2))
    obtain ⟨hm,hzero⟩ := gaussian_section_stable_direction hn (s.family i) a.p (g4Sigma a) hσ.1.le
      (g4Error C a) (g4Shift C a) (g4Ball a) v hdir
    exact ⟨v,hv,hm,hzero,herr⟩
  classical
  let v (i : ℕ) : Vec (s.params i).n := if h : ∃ v, Q i v then Classical.choose h else 0
  have hv : ∀ᶠ i in atTop, Q i (v i) := by
    filter_upwards [hQ] with i hi
    simpa only [v,dite_eq_left hi] using Classical.choose_spec hi
  refine ⟨v,hv.mono (fun i hi => ⟨hi.1,hi.2.1,hi.2.2.1⟩),?_⟩
  have htop := ((Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp hδlim).const_mul K
  rw [Real.zero_rpow hα.ne',mul_zero] at htop
  exact tendsto_const_nhds.squeeze' htop (Eventually.of_forall fun _ => measureReal_nonneg)
    (hv.mono fun _ hi => hi.2.2.2)

end Diffuse
