module
public import Critical.Cylinder
public import Mathlib.Probability.Martingale.Convergence
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory ProbabilityTheory
namespace Critical.Contact
variable {r t k d : ℕ} {p : Fin r → ℝ} {P : Data r} {a : ℝ}

theorem cyl_sum (f : PointSet k → ℝ) (x : Ω) :
    f (pref k x) = ∑ A, (cyl A).indicator (fun _ => f A) x := by
  simp [Set.indicator]

theorem continuous_pref (f : PointSet k → ℝ) : Continuous fun x => f (pref k x) := by
  simp_rw [cyl_sum f]
  exact continuous_finsetSum _ fun A _ => (cyl_clopen A).continuous_indicator continuous_const

theorem integral_pref (ha : a ∈ Set.Ioo (0:ℝ) 1) (f : PointSet k → ℝ) :
    (∫ x, f (pref k x) ∂law a) = avg a f := by
  simp_rw [cyl_sum f]
  rw [integral_finsetSum _ (fun A _ => (integrable_const _).indicator (cyl_clopen A).isClosed.measurableSet)]
  refine sum_congr rfl fun A _ => ?_
  rw [integral_indicator (cyl_clopen A).isClosed.measurableSet,setIntegral_const,smul_eq_mul,cyl_mass ha]

def heads : Filtration ℕ (inferInstance : MeasurableSpace Ω) where
  seq k := MeasurableSpace.comap (pref k) inferInstance
  mono' := by
    intro j k e S h
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le e
    obtain ⟨T,b,rfl⟩ := h
    exact ⟨front l ⁻¹' T,measurable_of_countable (front l) b,by ext; simp [pref_front]⟩
  le' k := measurable_iff_comap_le.mp (pref_meas k)

def process (P : Data r) (i : Fin r) (k : ℕ) (x : Ω) := P k i (pref k x)

theorem process_int (P : Data r) (i : Fin r) (k : ℕ) (a : ℝ) :
    Integrable (process P i k) (law a) :=
  (continuous_pref (P k i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem martingale (hp : Parameters p) (h : Consistent p P) (i : Fin r) :
    Martingale (process P i) heads (law (p i)) := by
  apply martingale_of_setIntegral_eq_succ _ (fun k => process_int P i k _)
  · intro k S hs
    obtain ⟨T,b,rfl⟩ := hs
    rw [← integral_indicator (pref_meas k b),← integral_indicator (pref_meas k b)]
    have l : (pref k ⁻¹' T).indicator (process P i k) =
        fun x => T.indicator (P k i) (pref k x) := by ext x; by_cases v : pref k x ∈ T <;> simp [process,Set.indicator,Set.mem_preimage,v]
    have u : (pref k ⁻¹' T).indicator (process P i (k+1)) =
        fun x => (front 1 ⁻¹' T).indicator (P (k+1) i) (pref (k+1) x) := by
      ext x; by_cases v : pref k x ∈ T <;> simp [process,Set.indicator,Set.mem_preimage,pref_front,v]
    rw [l,u,integral_pref (hp.valid i),integral_pref (hp.valid i),avg_succ]
    apply congrArg (avg (p i))
    funext A
    rw [h k]
    by_cases d : A ∈ T <;> simp [combine,Set.indicator,d]
  intro k
  have m : Measurable[heads k] (pref k) := measurable_iff_comap_le.mpr le_rfl
  exact ((measurable_of_countable (P k i)).comp m).stronglyMeasurable
end Critical.Contact
