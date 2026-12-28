module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set

namespace Window.Pairs
noncomputable section

/-- Unit-interval translation averages enlarge the support strip by
at most one grid step. The consecutive difference enlarges it by two. -/
theorem trial_average_strip_support {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℝ × ℝ → F) (R d : ℝ) (hd : 0 ≤ d)
    (hzero : ∀ p, R ≤ |p.2| → f p = 0) :
    let A := fun p : ℝ × ℝ => ∫ s in Ioc (0 : ℝ) 1, f (p - s • ((0 : ℝ),d))
    (∀ p : ℝ × ℝ, R+d ≤ |p.2| → A p = 0) ∧
      ∀ p : ℝ × ℝ, R+2*d ≤ |p.2| → A p - A (p-(0,d)) = 0 := by
  intro A
  have ha (p : ℝ × ℝ) (hp : R+d ≤ |p.2|) : A p = 0 := by
    change (∫ s in Ioc (0 : ℝ) 1, f (p - s • ((0 : ℝ),d))) = 0
    calc
      _ = ∫ _ : ℝ in Ioc (0 : ℝ) 1, (0 : F) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        apply hzero
        change R ≤ |p.2-s*d|
        have hsd : |s*d| ≤ d := by
          rw [abs_of_nonneg (mul_nonneg hs.1.le hd)]
          simpa using mul_le_mul_of_nonneg_right hs.2 hd
        have htri := abs_add_le (p.2-s*d) (s*d)
        rw [sub_add_cancel] at htri
        linarith
      _ = 0 := by simp
  refine ⟨ha, ?_⟩
  intro p hp
  rw [ha p (by linarith), ha (p-(0,d)), sub_self]
  change R+d ≤ |p.2-d|
  have htri := abs_add_le (p.2-d) d
  rw [sub_add_cancel, abs_of_nonneg hd] at htri
  linarith

end
end Window.Pairs
