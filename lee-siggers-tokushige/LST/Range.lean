module

public import LST.Main

@[expose] public section

namespace LST
variable {t n : ℕ} {p : ℝ}

/-- The closed intervals of the conjecture cover every positive bias below one half. -/
theorem wins_exists (ht : 1 ≤ t) (hp : 0 < p) (hq : p < 1/2) : ∃ r, Wins p t r := by
  have hd : 0 < 1-2*p := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (p*((t:ℝ)-1)/(1-2*p))
  rw [div_lt_iff₀ hd] at hk
  have hex : ∃ r : ℕ, p*(t+2*(r:ℝ)+1) ≤ r+1 := ⟨k,by linarith⟩
  let r := Nat.find hex
  refine ⟨r,?_,Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos r with e|e
  · rw [e]
    simp only [Nat.cast_zero,mul_zero,add_zero]
    exact mul_nonneg hp.le (sub_nonneg.mpr (by exact_mod_cast ht))
  · have he := Nat.find_min hex (show r-1 < Nat.find hex from Nat.sub_lt e one_pos)
    rw [Nat.cast_sub e,Nat.cast_one] at he
    linarith

/-- Version with the winning index supplied by the proof. -/
theorem below_all (n : ℕ) (ht : 1 ≤ t) (hp : 0 < p) (hq : p < 1/2) :
    ∃ r, Wins p t r ∧ ∀ A B : Family n, Cross t A B →
      μ p A * μ p B ≤ G p t r ^ 2 ∧
      (μ p A * μ p B = G p t r ^ 2 ↔ ∃ j, Wins p t j ∧ Common t j A B) := by
  obtain ⟨r,hr⟩ := wins_exists ht hp hq
  exact ⟨r,hr,lee_siggers_tokushige_proof.1 n t r p ht hp hq hr⟩
end LST
