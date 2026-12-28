module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

namespace WindowCompare


theorem partition_repair_iteration
    (State : ℕ → Type*) (missing link : ∀ h, State h → ℝ) (Solved : ∀ h, State h → Prop)
    (b₀ a η C : ℝ) (hb₀ : 0 < b₀) (ha : 0 < a) (hη : 0 < η) (hC : 0 ≤ C)
    (hsmall : 2*b₀ ≤ 1/2) (hηa : 2*η ≤ 1-a)
    (hdensity : 4 * (C * Real.sqrt (2*b₀)) ≤ 1)
    (hlinks : 2 * (2*C/η) * b₀ ≤ a/2)
    (nonnegative : ∀ h (s : State h), 0 ≤ missing h s)
    (base : ∀ h (s : State h), (h : ℝ) * missing h s < 1 → Solved h s)
    (step : ∀ (h : ℕ) (s : State h), 2 ≤ h → 1 ≤ (h : ℝ) * missing h s →
      missing h s ≤ 2*b₀ → link h s ≤ 1-a/2 →
      ∃ t : State (h-1), (Solved (h-1) t → Solved h s) ∧
        ((missing (h-1) t ≤ missing h s - η/(2*h) ∧ link (h-1) t ≤ link h s + C/h) ∨
         (missing (h-1) t ≤ missing h s + C * Real.sqrt (missing h s) / h^2 ∧
           link (h-1) t ≤ 2*η)))
    (h : ℕ) (hh : 0 < h) (s : State h)
    (hm : missing h s ≤ b₀) (hl : link h s ≤ 1-a) : Solved h s := by
  let c := C * Real.sqrt (2*b₀)
  let K := 2*C/η
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKη : K * η = 2*C := by dsimp [K]; field_simp
  have hc₁ : 4*c ≤ 1 := hdensity
  suffices hgo : ∀ h (s : State h), 0 < h →
      missing h s ≤ 2*b₀ → link h s ≤ 1-a/2 →
      missing h s - c/h ≤ b₀ →
      link h s + K*(missing h s - c/h) ≤ 1-a + K*b₀ → Solved h s by
    have hcr : 0 ≤ c / h := by positivity
    have hh₁ : missing h s - c/h ≤ b₀ := by linarith
    exact hgo h s hh (by linarith) (by linarith) hh₁
      (add_le_add hl (mul_le_mul_of_nonneg_left hh₁ hK))
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hn hb hl hpot hlpot
    by_cases hs : (n : ℝ) * missing n s < 1
    · exact base n s hs
    have hrun := le_of_not_gt hs
    have hn₂ : 2 ≤ n := by
      by_contra! h
      have he : n = 1 := by omega
      subst n
      simp only [Nat.cast_one, one_mul] at hrun
      linarith
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hmR : 0 < ((n-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
    have hcast : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    obtain ⟨t, lift, hstep⟩ := step n s hn₂ hrun hb hl
    let B := missing (n-1) t
    let D := link (n-1) t
    have horder : ((n-1 : ℕ) : ℝ) ≤ n := by linarith
    have hchange : c / (n : ℝ)^2 ≤ c / ((n-1 : ℕ) : ℝ) - c / n := by
      rw [hcast]
      have hn₁ : 0 < (n : ℝ) - 1 := hcast ▸ hmR
      field_simp
      nlinarith only [hc]
    have hchange₀ : c/n ≤ c / ((n-1 : ℕ) : ℝ) := by
      linarith [div_nonneg hc (sq_nonneg (n : ℝ))]
    have hsize : 1 ≤ 4*b₀ * (n-1 : ℕ) := by
      have hn₂R : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
      have hmul := mul_le_mul_of_nonneg_left hb hnR.le
      have hmul' := mul_le_mul_of_nonneg_left
        (show (n : ℝ) ≤ 2 * (n-1 : ℕ) by linarith) (show 0 ≤ 2*b₀ by positivity)
      linarith
    have htail : c / ((n-1 : ℕ) : ℝ) ≤ b₀ := by
      apply (div_le_iff₀ hmR).mpr
      linarith
    have hbd : B - c / ((n-1 : ℕ) : ℝ) ≤ b₀ := by
      rcases hstep with ⟨h₁,_⟩ | ⟨h₁,_⟩
      · change B ≤ missing n s - η / (2*n) at h₁
        have hδ : 0 ≤ η / (2 * (n : ℝ)) := by positivity
        linarith
      · change B ≤ missing n s + C * Real.sqrt (missing n s) / (n : ℝ)^2 at h₁
        have he : C * Real.sqrt (missing n s) / (n : ℝ)^2 ≤ c / (n : ℝ)^2 := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) hC) (sq_nonneg _)
        linarith
    have hld : D + K*(B-c / ((n-1 : ℕ) : ℝ)) ≤ 1-a + K*b₀ := by
      rcases hstep with ⟨h₁,h₂⟩ | ⟨_,h₂⟩
      · change B ≤ missing n s - η / (2*n) at h₁
        change D ≤ link n s + C/n at h₂
        have he := mul_le_mul_of_nonneg_left (show B-c / ((n-1 : ℕ) : ℝ) ≤
          missing n s-c/n-η/(2*n) by linarith) hK
        have heq : K * (η/(2*(n : ℝ))) = C/n := by
          rw [← mul_div_assoc, hKη]
          field_simp
        simp only [mul_sub, heq] at he
        linarith only [hlpot, he, h₂]
      · exact add_le_add (h₂.trans hηa) (mul_le_mul_of_nonneg_left hbd hK)
    have hB : B ≤ 2*b₀ := by linarith
    have hD : D ≤ 1-a/2 := by
      have hc' := mul_le_mul_of_nonneg_left htail hK
      have h' := mul_nonneg hK (nonnegative _ t)
      nlinarith
    exact lift (ih (n-1) (by omega) t (by omega) hB hD hbd hld)

end WindowCompare
