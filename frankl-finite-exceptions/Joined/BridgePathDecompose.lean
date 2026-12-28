module

public import Joined.BridgeBuild
public import Joined.BridgeIsometry

@[expose] public section

/-! Exact tent expansion down to the terminal sampling scale (§3.2). -/

open Finset

noncomputable section

namespace Diffuse

/-- Centered count error on one interval, in units of observed points. -/
def bridgeLocalDeviation (σ : ℝ) (l α k i : ℕ) (S : ℝ) (w : ℕ → ℝ) : ℝ :=
  (cnt l α k i w : ℝ) - i*((k : ℝ)/l) - σ*(gsum l α S i w-i*(S/l))

def bridgeSplitError (σ : ℝ) (l α k : ℕ) (w : ℕ → ℝ) : ℝ :=
  let s := l/2
  let q := splitChildCount l k (w (α+s))
  (q : ℝ) - s*((k : ℝ)/l) -
    σ*Real.sqrt ((s : ℝ)*(l-(s : ℝ))/l)*w (α+s)

/-- Iterating the signed interpolation errors, stopping at length
strictly below twice the terminal scale. -/
def bridgePathExpression (r : ℕ) (σ : ℝ) (l α k i : ℕ) (S : ℝ) (w : ℕ → ℝ) : ℝ :=
  if l < 2*r ∨ l ≤ 1 then bridgeLocalDeviation σ l α k i S w
  else
    let s := l/2
    let q := splitChildCount l k (w (α+s))
    let S' := lsum l α S w
    if i ≤ s then
      (i : ℝ)/s * bridgeSplitError σ l α k w +
        bridgePathExpression r σ s α q i S' w
    else
      ((l : ℝ)-i)/(l-(s : ℝ)) * bridgeSplitError σ l α k w +
        bridgePathExpression r σ (l-s) (α+s) (k-q) (i-s) (S-S') w
termination_by l
decreasing_by all_goals omega

/-- No losses are introduced in the bisection: an error is exactly the
tent-weighted sum along its path, plus the terminal error. -/
theorem bridge_path_exact (r : ℕ) (σ : ℝ) (w : ℕ → ℝ)
    (l : ℕ) : ∀ (α k i : ℕ) (S : ℝ), k ≤ l → i ≤ l →
    bridgeLocalDeviation σ l α k i S w = bridgePathExpression r σ l α k i S w := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro α k i S hk hi
    rw [bridgePathExpression]
    by_cases ht : l < 2*r ∨ l ≤ 1
    · rw [ite_eq_left ht]
    · rw [ite_eq_right ht]
      have hl : 2 ≤ l := by omega
      unfold bridgeLocalDeviation
      rw [cnt_split (by omega) hk]
      obtain ⟨hL,hq,hR⟩ := splitChildCount_support hk (w (α+l/2))
      let s := l/2
      let q := splitChildCount l k (w (α+s))
      let S' := lsum l α S w
      have h₀ : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
      have h₁ : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by dsimp [s]; omega)
      change (0 : ℝ) < (l / 2 : ℕ) at h₁
      have h₂ : (0 : ℝ) < (l : ℝ) - s := by
        have hh : s < l := by dsimp [s]; omega
        exact sub_pos.mpr (by exact_mod_cast hh)
      change (0 : ℝ) < (l : ℝ) - (l/2 : ℕ) at h₂
      by_cases hleft : i ≤ s
      · have hh : i ≤ l/2 := hleft
        simp only [ite_eq_left hh]
        rw [gsum_left hl hleft, ← ih s (by dsimp [s]; omega) α q i S' hL hleft]
        dsimp [bridgeLocalDeviation, bridgeSplitError, S', lsum, s, q]
        field_simp [h₀.ne', h₁.ne']
        ring
      · have hne : ¬ i ≤ l/2 := hleft
        simp only [ite_eq_right hne]
        have he : gsum l α S i w = S' + gsum (l-s) (α+s) (S-S') (i-s) w := by
          conv_lhs => rw [show i = l/2 + (i-l/2) by omega]
          exact gsum_right hl
        rw [he, ← ih (l-s) (by dsimp [s]; omega) (α+s) (k-q) (i-s) (S-S') hR (by omega)]
        dsimp only [bridgeLocalDeviation, bridgeSplitError]
        push_cast [Nat.cast_sub (by omega : s ≤ i), Nat.cast_sub (by omega : s ≤ l),
          Nat.cast_sub hq]
        dsimp [S', lsum, s, q]
        simp only [Nat.cast_sub hq]
        field_simp [h₀.ne', h₂.ne']
        ring

/-- Within a terminal interval the residual count error is at most the
number of chosen points, plus the centered Gaussian variation. -/
theorem bridge_terminal_error (σ : ℝ) (l α k i : ℕ) (S : ℝ) (w : ℕ → ℝ)
    (hl : 0 < l) (hk : k ≤ l) (hi : i ≤ l) :
    |bridgeLocalDeviation σ l α k i S w| ≤
      k + |σ*(gsum l α S i w - i*(S/l))| := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hc : (cnt l α k i w : ℝ) ≤ k := by
    exact_mod_cast (show cnt l α k i w ≤ k by
      unfold cnt
      exact (card_le_card (filter_subset _ _)).trans_eq (bridgeBuild_card l α k w hk))
  have hh : (i : ℝ)*((k : ℝ)/l) ≤ k := by
    calc
      _ ≤ (l : ℝ)*(k/l) := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
      _ = _ := by field_simp
  have hdiff : |(cnt l α k i w : ℝ)-i*((k : ℝ)/l)| ≤ k :=
    abs_le.mpr ⟨by linarith [show (0 : ℝ) ≤ cnt l α k i w by positivity],
      by linarith [show 0 ≤ (i : ℝ)*((k : ℝ)/l) by positivity]⟩
  exact (abs_sub _ _).trans (add_le_add_left hdiff _)

end Diffuse
