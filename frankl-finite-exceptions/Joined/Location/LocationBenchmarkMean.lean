module

public import Joined.Location.BenchmarkFixed
public import Joined.Location.LocationHomogeneous

@[expose] public section

namespace Window.Location

open Filter
open scoped Topology

/-- The benchmark scale is positive eventually and tends to zero in
both location regimes. -/
theorem location_benchmark_scale_limit {s : Sequence} (hs : s.Base) (hCase : LocationCase s) :
    Tendsto (fun i => (s.params i).locationZ) atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, 0 < (s.params i).locationZ := by
  have hLamθ : Tendsto (fun i => (s.params i).lam*(s.params i).θ) atTop (𝓝 0) := by
    rcases hCase with ⟨L,hL,_⟩ | hΔ
    · simpa only [mul_zero] using hL.2.mul hs.2.2
    · have hz := hΔ.2.1.pow 2
      simp only [zero_pow (by decide : 2 ≠ 0)] at hz
      refine squeeze_zero' (.of_forall fun i => mul_nonneg
        ((by norm_num : (0:ℝ) ≤ 1/100).trans (Sequence.lambda_lower hs i))
        (Sequence.theta_pos hs i).le) ?_ hz
      filter_upwards [hs.2.2.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with i hi
      rw [Parameters.Z,Real.sq_sqrt (Sequence.Zsq_nonneg hs i)]
      exact (rough_zsq_bounds (hs.1 i).1 (hs.1 i).2.2.1 hi.le).1
  have hAB := location_parameters_positive hs hCase
  have hBound : ∀ᶠ i in atTop, let a := s.params i
      0 < a.locationA*a.locationB/a.d ∧ a.locationA*a.locationB/a.d ≤ a.lam*a.θ := by
    filter_upwards [hAB,(parameter_growth hs).2.eventually_gt_atTop 0] with i hi hdi
    let a := s.params i
    have hθ := Sequence.theta_pos hs i
    have hr : (0:ℝ) < a.r := by exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
    have hD : (0:ℝ) < a.d := by exact_mod_cast hdi
    have hN : (0:ℝ) < a.N₀ := by
      have ha : a.t+a.d ≤ a.n := (hs.1 i).1.2.2
      have hD' : 0 < a.d := hdi
      exact_mod_cast (show 0 < a.N₀ by unfold Parameters.N₀; omega)
    have hNu : a.n ≤ a.r*a.d := by
      have h := (hs.1 i).2.2.1
      unfold Parameters.u at h
      exact_mod_cast sub_nonneg.mp h
    have ht : a.lam+a.U ≤ a.θ*a.d := by
      have he : a.lam+a.U = a.θ*((a.N₀:ℝ)/a.r) := by
        unfold Parameters.lam Parameters.U Parameters.θ
        field_simp
      rw [he]
      apply mul_le_mul_of_nonneg_left _ hθ.le
      apply (div_le_iff₀ hr).2
      have hN' : (a.N₀:ℝ) ≤ (a.r:ℝ)*a.d := by
        exact_mod_cast (Nat.sub_le a.n a.t).trans hNu
      linarith only [hN']
    have hA : 0 < a.locationA := hi.1
    have hB : 0 < a.locationB := hA.trans_le hi.2
    have hA' : a.locationA ≤ a.lam := by unfold Parameters.locationA; linarith
    have hB' : a.locationB ≤ a.θ*a.d := by unfold Parameters.locationB; linarith only [ht]
    refine ⟨div_pos (mul_pos hA hB) hD,?_⟩
    apply (div_le_iff₀ hD).2
    exact (mul_le_mul hA' hB' hB.le (hA.le.trans hA')).trans_eq (by ring)
  constructor
  · have hm : Tendsto (fun i => (s.params i).locationA*(s.params i).locationB/(s.params i).d)
        atTop (𝓝 0) :=
      squeeze_zero' (hBound.mono fun _ hi => hi.1.le) (hBound.mono fun _ hi => hi.2) hLamθ
    simpa only [Parameters.locationZ,Real.sqrt_zero,mul_zero] using hm.sqrt.const_mul 2
  · filter_upwards [hBound] with i hi
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hi.1)

/-- Lemma 19.2 supplies the lower mean bound for the concrete reference test. -/
theorem location_homogeneous_lower_mean {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i))) (ε : ℝ) (hε : 0 < ε)
    (hε₁ : ε ≤ 1/1000) (K : ℕ → ℕ) (hLoc : LocationWidths s K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, -(C*(s.params i).locationZ) ≤ (locationHomogeneous s ε).mu i := by
  let c := √(2*Real.pi)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨2/c,by positivity,?_⟩
  filter_upwards [location_benchmark s hs hCase K hLoc 1 (by norm_num),
    location_end_tests_valid hs hCase hf ε hε hε₁] with i hi hG
  have hE := hG.2.2.2.2
  change expectation (slice ((s.params i).r*(s.params i).d) (s.params i).d) (locationF0 s ε i) = _ at hE
  have hμ : (locationHomogeneous s ε).mu i =
      expectation (slice (s.params i).n (s.params i).d) (familyTest (s.family i))-1/2 := by
    unfold HomogeneousSequence.mu HomogeneousSequence.average
    change expectation (slice ((s.params i).r*(s.params i).d) (s.params i).d) (locationF0 s ε i)-
      1/(1+1) = _
    rw [hE]
    norm_num
  rw [hμ]
  have h := (div_le_iff₀ hc).mpr (show -(1+1)*(s.params i).locationZ ≤
      (expectation (slice (s.params i).n (s.params i).d) (familyTest (s.family i))-1/2)*c from
        by rw [mul_comm _ c]; exact hi)
  convert h using 1
  ring

end Window.Location
