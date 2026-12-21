module

public import DebSokal.Reversed.Interpolation
public import DebSokal.Reversed.Reduction

/-!
# Increments between zero and eight

Apply the endpoint certificates and interpolate the constant and linear offset
coefficients. The constant term stays strictly positive on the required columns. The
quadratic coefficient is nonnegative independently of the increment.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four

lemma base_eight (h01 : Propagates tab01) (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) :
    Strong l.length (eval (frame l) st + (8:ℝ) • eval (frame l) D01) := by
  have h := run_strict (shortAdd table_empty short01) correction_empty
    (combine_prop (show Propagates table from stage_eq) h01) pass08
    (by decide +kernel) l hl
  rw [combine_run] at h
  exact h

lemma linear_eight (h10 : Propagates tab10) (h11 : Propagates tab11)
    (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) :
    Good (eval (frame l) D10 + (8:ℝ) • eval (frame l) D11) := by
  have h := run_good (shortAdd short10 short11) tiny1
    (combine_prop h10 h11) pass18 l hl
  rw [combine_run] at h
  exact h

theorem low (h01 : Propagates tab01) (h10 : Propagates tab10)
    (h11 : Propagates tab11) (h20 : Propagates tab20) (l : List ℝ) (hl : ∀ a ∈ l, 0 < a)
    {a t : ℝ} (ha : 1 ≤ a) (ht : 0 ≤ t) (hu : t ≤ 8) :
    Strong l.length (combination l a t) := by
  have hD : Good (eval (frame l) D10) := run_good short10 tiny1 h10 pass10 l hl
  have hF : Good (eval (frame l) D20) := run_good short20 tiny2 h20 pass20 l hl
  exact affine_pos (certified l hl) (base_eight h01 l hl) hD (linear_eight h10 h11 l hl)
    hF ha ht hu

end DebSokal.Four
