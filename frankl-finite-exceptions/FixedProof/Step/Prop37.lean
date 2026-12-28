module

public import FixedProof.Step.Prop36

@[expose] public section

/-! **Proposition 37**: the reduction to (Step), for all three ranges. -/
open Finset
open scoped BigOperators Pointwise

namespace Last

/-- **Proposition 37.** Let `m₀` be a cut with (S), `S_* = S(m₀)`. If (Step) holds, with fixed constants `ε` and `D`, at every pure width `m` that
satisfies (S), with `S(m) ≤ S_*` and `|m - m₀| ≤ S_* / H`, then the family is a block. The quality `η₁` of (S) at the widths `m` is arbitrary. -/
theorem reduction_step {r : ℕ} (hr : 3 ≤ r) : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ → ∃ (ε : ℝ) (D : ℕ), 0 < ε ∧ ∀ η₁ : ℝ, 0 < η₁ → ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ {n t u d m₀ K₀ : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}, Cut r n t u d m₀ K₀ h η F → η ≤ η₀ →
      (∀ (m K : ℕ) (η' : ℝ), η' ≤ η₁ → Cut r n t u d m K h η' F → transition r m d K F δ₀ ≤ transition r m₀ d K₀ F δ₀ →
        |(m : ℝ) - m₀| * HH h m₀ ≤ transition r m₀ d K₀ F δ₀ → StepAt r n m d K h F δ₀ ε D) →
      ∃ m K : ℕ, m = t + r * K ∧ m ≤ n ∧ F = block n d m K := by
  obtain ⟨δ₁, d1, H⟩ := move_cut hr
  refine ⟨δ₁, d1, fun δ₀ δ0 hδ => ?_⟩
  obtain ⟨C, C1, ε, D, η₂, ε0, h20, H⟩ := H δ₀ δ0 hδ
  refine ⟨ε, D, ε0, fun η₁ h10 => ?_⟩
  obtain ⟨ηt, ht0, HT⟩ := Cut.trans_spec hr δ0 one_pos le_rfl
  obtain ⟨η₀, h0, HN⟩ := near_widths hr (C₁ := 4 / 3 * C) (Q := 4 / 3 * C) (ηb := min η₁ (min η₂ ηt)) δ0 (by linarith) (by positivity) (by linarith)
  refine ⟨η₀, h0, fun {n t u d m₀ K₀ h η F} c hη hst => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = transition r m₀ d K₀ F δ₀ := ⟨_, rfl⟩
  obtain ⟨hs, S1, SQ, _, move⟩ := HN c hη S hS
  rw [← hS] at hst
  by_contra hne
  push Not at hne
  have S1' : (1 : ℝ) ≤ S := by exact_mod_cast S1
  have H0 := c.HH0
  have main : ∀ s m K : ℕ, m = t + r * K → transition r m d K F δ₀ = s → s ≤ S → |(m : ℝ) - m₀| + 4 / 3 * C * (s : ℝ) ^ 2 ≤ 4 / 3 * C * (S : ℝ) ^ 2 → s = 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro m K hm hs hsS hd
      by_contra hs0
      have hd' : |(m : ℝ) - m₀| ≤ 4 / 3 * C * (S : ℝ) ^ 2 := by linarith [show 0 ≤ 4 / 3 * C * (s : ℝ) ^ 2 by positivity]
      obtain ⟨η', h1, c', _⟩ := move m K hm hd'
      have st := hst m K η' (h1.trans (min_le_left _ _)) c' (hs ▸ hsS) (by
        calc _ ≤ 4 / 3 * C * (S : ℝ) ^ 2 * HH h m₀ := by gcongr
          _ = S * (S * HH h m₀ * (4 / 3 * C)) := by ring
          _ ≤ S * 1 := by gcongr
          _ = _ := mul_one _)
      obtain ⟨m', K', k1, k2, k3⟩ := H c' (h1.trans ((min_le_right _ _).trans (min_le_left _ _))) st hne
      rw [hs] at k2 k3
      have k4 : ((transition r m' d K' F δ₀ : ℕ) : ℝ) ≤ s / 2 := by
        have : 2 * ((transition r m' d K' F δ₀ : ℕ) : ℝ) ≤ s := by exact_mod_cast k3
        linarith
      have tri : |(m' : ℝ) - m₀| ≤ |(m' : ℝ) - m| + |(m : ℝ) - m₀| := abs_sub_le _ _ _
      have k5 : ((transition r m' d K' F δ₀ : ℕ) : ℝ) ^ 2 ≤ (s / 2 : ℝ) ^ 2 := by gcongr
      have k6 : |(m' : ℝ) - m₀| + 4 / 3 * C * ((transition r m' d K' F δ₀ : ℕ) : ℝ) ^ 2 ≤ 4 / 3 * C * (S : ℝ) ^ 2 := by
        have : 4 / 3 * C * ((transition r m' d K' F δ₀ : ℕ) : ℝ) ^ 2 ≤ 4 / 3 * C * (s / 2 : ℝ) ^ 2 := by gcongr
        nlinarith
      have z := ih (transition r m' d K' F δ₀) (by omega) m' K' k1 rfl (by omega) k6
      -- `S(m') ≥ 1`
      obtain ⟨η'', h2, c'', _⟩ := move m' K' k1 (by linarith [show 0 ≤ 4 / 3 * C * ((transition r m' d K' F δ₀ : ℕ) : ℝ) ^ 2 by positivity])
      have := (HT c'' (h2.trans ((min_le_right _ _).trans (min_le_right _ _)))).1
      omega
  have := main S m₀ K₀ c.hm hS.symm le_rfl (by simp)
  omega

end Last
