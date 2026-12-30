module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
open MeasureTheory
namespace OrderGap

abbrev Point := ℝ × ℝ
abbrev Drawing (n : ℕ) := Fin n → Point

def det (a b c : Point) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def LineNull (μ : Measure Point) : Prop :=
  ∀ a b : Point, a ≠ b → μ {c | det a b c = 0} = 0

variable {n : ℕ}

def Simple (p : Drawing n) : Prop :=
  Function.Injective p ∧ ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det (p i) (p j) (p k) ≠ 0

/-- On simple drawings positivity on ordered triples also determines negativity
by transposition. The orbit is represented extensionally by its event. -/
def orbit (p : Drawing n) : Set (Drawing n) :=
  {q | Simple q ∧ ∃ σ : Equiv.Perm (Fin n), ∀ i j k,
    0 < det (q i) (q j) (q k) ↔ 0 < det (p (σ i)) (p (σ j)) (p (σ k))}

def Realizable (T : Set (Drawing n)) : Prop :=
  ∃ p, Simple p ∧ T = orbit p

def iid (n : ℕ) (μ : Measure Point) : Measure (Drawing n) :=
  Measure.pi (fun _ => μ)

def Gap (n : ℕ) (μ : Measure Point) (factor : ℝ) : Prop :=
  ∃ T U : Set (Drawing n), Realizable T ∧ Realizable U ∧ T ≠ U ∧
    (iid n μ).real T > factor * (iid n μ).real U

theorem measurable_orbit (p : Drawing n) : MeasurableSet (orbit p) := by sorry

theorem ae_simple (n : ℕ) (μ : Measure Point) [IsProbabilityMeasure μ]
    (hμ : LineNull μ) : ∀ᵐ p ∂iid n μ, Simple p := by sorry

theorem unlabelled_gap (n : ℕ) (hn : 2^88 ≤ n) (μ : Measure Point)
    [IsProbabilityMeasure μ] (hμ : LineNull μ) :
    Gap n μ ((n : ℝ) ^ ((n : ℝ) / 30)) := by sorry

theorem exponential_gap (n : ℕ) (hn : 2^88 ≤ n) (μ : Measure Point)
    [IsProbabilityMeasure μ] (hμ : LineNull μ) :
    Gap n μ (2 ^ n) := by sorry

end OrderGap
