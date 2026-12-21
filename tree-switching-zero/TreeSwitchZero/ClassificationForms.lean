module

public import TreeSwitchZero.ClassificationDegree

@[expose] public section


/-! Coefficient tests for real-rooted integral quadratics and cubics. -/
namespace TreeSwitchZero.Classification
open Polynomial Finset
open scoped Classical

def Quadratic (a b : ℤ) : Prop :=
  a^2 - 2*b < 6 → 0 < a^2 - 4*b → b ≠ 0 → 1+a+b ≠ 0 → 1-a+b ≠ 0 →
  (a = 0 ∧ b = -2) ∨ (a = -1 ∧ b = -1) ∨ (a = 1 ∧ b = -1)

def Cubic (a b c : ℤ) : Prop :=
  a^2 - 2*b < 6 → 0 < a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c →
  c ≠ 0 → 1+a+b+c ≠ 0 → -1+a-b+c ≠ 0 →
  (a = -1 ∧ b = -2 ∧ c = 1) ∨ (a = 1 ∧ b = -2 ∧ c = -1)

theorem test_quad {a b : ℤ} (ha : -3 ≤ a ∧ a ≤ 3) (hb : -2 ≤ b ∧ b ≤ 2) :
    Quadratic a b := by
  have t : ∀ i : Fin 7, ∀ j : Fin 5, Quadratic (i.val-3) (j.val-2) := by
    unfold Quadratic
    decide +kernel
  simpa [Int.toNat_of_nonneg (show 0 ≤ a + 3 by omega),
    Int.toNat_of_nonneg (show 0 ≤ b + 2 by omega)] using
    t ⟨(a+3).toNat, by omega⟩ ⟨(b+2).toNat, by omega⟩

theorem test_cubic {a b c : ℤ} (ha : -3 ≤ a ∧ a ≤ 3)
    (hb : -5 ≤ b ∧ b ≤ 5) (hc : -2 ≤ c ∧ c ≤ 2) : Cubic a b c := by
  have t : ∀ i : Fin 7, ∀ j : Fin 11, ∀ k : Fin 5, Cubic (i.val-3) (j.val-5) (k.val-2) := by
    unfold Cubic
    decide +kernel
  simpa [Int.toNat_of_nonneg (show 0 ≤ a + 3 by omega),
    Int.toNat_of_nonneg (show 0 ≤ b + 5 by omega),
    Int.toNat_of_nonneg (show 0 ≤ c + 2 by omega)] using
    t ⟨(a+3).toNat, by omega⟩ ⟨(b+5).toNat, by omega⟩ ⟨(c+2).toNat, by omega⟩

variable {f : ℚ[X]} (h : RealBlock f)
include h

theorem RealBlock.int_coeff (i : ℕ) :
    ∃ a : ℤ, (f.map (algebraMap ℚ ℝ)).coeff i = (a : ℝ) := by
  obtain ⟨p,hp⟩ := h.int_poly
  exact ⟨p.coeff i, by rw [hp, coeff_map]; simp⟩

theorem RealBlock.no_eval (hd : 2 ≤ f.natDegree) (a : ℤ) :
    (f.map (algebraMap ℚ ℝ)).eval (a : ℝ) ≠ 0 := by
  intro e
  exact h.no_integer hd a (Multiset.mem_toFinset.mpr ((mem_roots (h.monic.map _).ne_zero).mpr e))

end TreeSwitchZero.Classification
