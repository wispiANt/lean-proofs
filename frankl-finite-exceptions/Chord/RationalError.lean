module

public import Chord.BoxSoundness
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Chord

structure RationalError (factor value approx : ℝ) (magnitude error : ℚ) : Prop where
  magnitude_bound : |approx| ≤ (magnitude : ℝ)
  error_nonneg : 0 ≤ error
  error_bound : |value - approx| ≤ factor * (error : ℝ)

namespace RationalError

variable {s f g a b : ℝ} {M N ε η : ℚ}

theorem constant (s : ℝ) (q : ℚ) :
    RationalError s q q |q| 0 := by
  refine ⟨?_, le_rfl, ?_⟩
  · simp [Rat.cast_abs]
  · simp

theorem neg (h : RationalError s f a M ε) :
    RationalError s (-f) (-a) M ε := by
  refine ⟨by simpa using h.magnitude_bound, h.error_nonneg, ?_⟩
  rw [show -f - -a = -(f-a) by ring, abs_neg]
  exact h.error_bound

theorem add (h : RationalError s f a M ε) (k : RationalError s g b N η) :
    RationalError s (f+g) (a+b) (M+N) (ε+η) := by
  refine ⟨?_, add_nonneg h.error_nonneg k.error_nonneg, ?_⟩
  · exact (abs_add_le _ _).trans (by simpa using add_le_add h.magnitude_bound k.magnitude_bound)
  · rw [show f+g-(a+b) = (f-a)+(g-b) by ring, Rat.cast_add, mul_add]
    exact (abs_add_le _ _).trans (add_le_add h.error_bound k.error_bound)

theorem mul (h : RationalError s f a M ε) (k : RationalError s g b N η)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    RationalError s (f*g) (a*b) (M*N) (M*η+N*ε+ε*η) := by
  have hM := (abs_nonneg _).trans h.magnitude_bound
  have hN := (abs_nonneg _).trans k.magnitude_bound
  have hε : (0 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast h.error_nonneg
  have hη : (0 : ℝ) ≤ (η : ℝ) := by exact_mod_cast k.error_nonneg
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul, Rat.cast_mul]
    exact mul_le_mul h.magnitude_bound k.magnitude_bound (abs_nonneg _) hM
  · exact_mod_cast add_nonneg (add_nonneg (mul_nonneg hM hη) (mul_nonneg hN hε)) (mul_nonneg hε hη)
  · have h₁ : |a * (g-b)| ≤ s * ((M : ℝ) * η) := by
      rw [abs_mul, ← mul_left_comm (M : ℝ)]
      exact mul_le_mul h.magnitude_bound k.error_bound (abs_nonneg _) hM
    have h₂ : |(f-a) * b| ≤ s * ((N : ℝ) * ε) := by
      rw [abs_mul, mul_comm _ (|b|), ← mul_left_comm (N : ℝ)]
      exact mul_le_mul k.magnitude_bound h.error_bound (abs_nonneg _) hN
    have h₃ : |(f-a) * (g-b)| ≤ s * ((ε : ℝ) * η) := by
      rw [abs_mul]
      calc
        _ ≤ (s * (ε : ℝ)) * (s * (η : ℝ)) :=
          mul_le_mul h.error_bound k.error_bound (abs_nonneg _) (mul_nonneg hs hε)
        _ = (s*s) * ((ε : ℝ) * η) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by simpa using mul_le_mul_of_nonneg_right hs₁ hs) (mul_nonneg hε hη)
    rw [show f*g-a*b = a*(g-b)+(f-a)*b+(f-a)*(g-b) by ring]
    simp only [Rat.cast_add, Rat.cast_mul, mul_add]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)

theorem exactInput (s f : ℝ) (M : ℚ) (h : |f| ≤ (M : ℝ)) :
    RationalError s f f M 0 := by
  exact ⟨h, le_rfl, by simp⟩

theorem unitFactor {r : ℚ} (h : RationalError s f a M ε) {hmax : ℝ}
    (hs : s ≤ hmax) (hε : hmax * (ε : ℝ) ≤ (r : ℝ)) :
    RationalError 1 f a M r := by
  have hε₀ : 0 ≤ (ε : ℝ) := by exact_mod_cast h.error_nonneg
  have hbound := (mul_le_mul_of_nonneg_right hs hε₀).trans hε
  refine ⟨h.magnitude_bound, ?_, by simpa only [one_mul] using h.error_bound.trans hbound⟩
  exact_mod_cast (abs_nonneg (f-a)).trans (h.error_bound.trans hbound)

end RationalError
end Chord
