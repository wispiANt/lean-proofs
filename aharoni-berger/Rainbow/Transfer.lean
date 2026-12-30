module
public import Rainbow.Bridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Rainbow
variable {I X Y : Type} [Fintype X] [Fintype Y] {E : Board I X Y} {R : Finset I}

def Quadratic : Prop := ∀ d : ℕ, ∃ k, Lower d k ∧ d*d ≤ 64*k

theorem square_of_quadratic (hq : Quadratic) (m : ℕ) (hn : 1 ≤ R.card)
    (hr : Rows E R m) (hm : (m : ℝ) > (R.card : ℝ) - 1 + 8 * Real.sqrt ((R.card : ℝ) - 1)) :
    Full E R := by
  apply full_of_lower hr
  intro s hs
  have hsn : (s : ℝ) + 1 ≤ R.card := by exact_mod_cast hs
  have hn' : (1 : ℝ) ≤ R.card := by exact_mod_cast hn
  have hp := Real.sqrt_nonneg ((R.card : ℝ) - 1)
  have hms : s ≤ m := by exact_mod_cast (show (s : ℝ) ≤ m by linarith)
  obtain ⟨k,hk,hqk⟩ := hq (m-s)
  refine ⟨hms,k,hk,?_⟩
  have hu : 8 * Real.sqrt ((R.card : ℝ) - 1) < ((m-s : ℕ) : ℝ) := by
    rw [Nat.cast_sub hms]
    linarith
  have hv := pow_lt_pow_left₀ hu (by linarith) (by decide : (2 : ℕ) ≠ 0)
  rw [mul_pow, Real.sq_sqrt (by linarith)] at hv
  have hw : ((m-s : ℕ) : ℝ) * ((m-s : ℕ) : ℝ) ≤ 64 * k := by exact_mod_cast hqk
  exact_mod_cast (show (s : ℝ) < k by linarith [sq (((m-s : ℕ) : ℝ))])

/-- Uniform asymptotic lower estimate with the threshold outside the family. -/
def EventuallyQuadratic : Prop := ∀ c : ℝ, 0 < c → c < 1/2 →
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∃ k, Lower d k ∧ c * (d : ℝ)^2 ≤ k

theorem asymptotic_of_lower (hq : EventuallyQuadratic) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {I X Y : Type} [Fintype X] [Fintype Y] (E : Board I X Y)
      (R : Finset I) (m : ℕ), N ≤ R.card → Rows E R m →
      (R.card : ℝ) + (Real.sqrt 2 + ε) * Real.sqrt R.card ≤ m → Full E R := by
  let a := Real.sqrt 2 + ε
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have ha : 1 < a := by unfold a; nlinarith [Real.sqrt_nonneg 2]
  have hb : 2 < a^2 := by unfold a; nlinarith [Real.sqrt_nonneg 2]
  obtain ⟨D,hD⟩ := hq (1/a^2) (by positivity) (by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith)
  refine ⟨D^2,?_⟩
  intro I X Y _ _ E R m hn hr hm
  apply full_of_lower hr
  intro s hs
  have hs' : (s : ℝ) < R.card := by exact_mod_cast hs
  have hp := Real.sqrt_nonneg R.card
  have he := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) R.card)
  have hd : (D : ℝ)^2 ≤ R.card := by exact_mod_cast hn
  have hle : (D : ℝ) ≤ Real.sqrt R.card := by nlinarith
  change (R.card : ℝ) + a * Real.sqrt R.card ≤ m at hm
  have hms : s ≤ m := by exact_mod_cast (show (s : ℝ) ≤ m by nlinarith)
  have hu : a * Real.sqrt R.card ≤ ((m-s : ℕ) : ℝ) := by
    rw [Nat.cast_sub hms]; linarith
  have hd' : D ≤ m-s := by exact_mod_cast (show (D : ℝ) ≤ ((m-s : ℕ) : ℝ) by nlinarith)
  obtain ⟨k,hk,hqk⟩ := hD _ hd'
  refine ⟨hms,k,hk,?_⟩
  have hv := pow_le_pow_left₀ (by positivity) hu 2
  rw [mul_pow,he] at hv
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hqk
  have hnk : (R.card : ℝ) ≤ k := by
    apply le_of_mul_le_mul_left _ (show 0 < a^2 by positivity)
    nlinarith
  exact_mod_cast hs'.trans_le hnk

end Rainbow
