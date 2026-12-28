module

public import Joined.Projection
public import Joined.Witness

@[expose] public section

/-! The explicit witness margin and its use in the zero-sum step of G4. -/

open Filter
open scoped BigOperators Topology

namespace Diffuse

/-- The G4 enlargement margin is eventually smaller than `λ` if
`S ≤ λ`. This estimate does not use a relation between `r` and `S`. -/
theorem G4_eventually_margin_lt (lam : ℕ → ℝ) (S : ℕ → ℕ) (C : ℝ)
    (hC : 0 ≤ C) (hlam : Tendsto lam atTop atTop)
    (hS : ∀ᶠ i in atTop, (S i : ℝ) ≤ lam i) :
    ∀ᶠ i in atTop, C * (Real.log (2 + S i) + 1 + Real.log (2 + S i)) +
      2 * Real.sqrt (S i) < lam i := by
  filter_upwards [hlam.eventually_gt_atTop ((9 * C + 3) ^ 2), hS] with i hi hSi
  have hlarge : 1 ≤ lam i := by nlinarith
  have hsqrt : 9 * C + 3 < Real.sqrt (lam i) := by
    exact (Real.lt_sqrt (by positivity)).2 hi
  have hterm : Real.sqrt (2 + S i : ℝ) ≤ 2 * Real.sqrt (lam i) := by
    have h1 : 2 + (S i : ℝ) ≤ 4 * lam i := by linarith
    have h2 := Real.sqrt_le_sqrt h1
    have hfour : Real.sqrt 4 = 2 := by
      have h := Real.sq_sqrt (by norm_num : 0 ≤ (4 : ℝ))
      nlinarith [Real.sqrt_nonneg (4 : ℝ)]
    rwa [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), hfour] at h2
  have hlog := Real.log_le_sub_one_of_pos
    (Real.sqrt_pos.2 (by positivity : 0 < 2 + (S i : ℝ)))
  rw [Real.log_sqrt (by positivity)] at hlog
  have hlogs : Real.log (2 + S i) ≤ 4 * Real.sqrt (lam i) := by linarith
  have hsum : Real.log (2 + S i) + 1 + Real.log (2 + S i) ≤
      9 * Real.sqrt (lam i) := by linarith
  have hroot := Real.sqrt_le_sqrt hSi
  have hpos : 0 < Real.sqrt (lam i) := by linarith
  have hsq := Real.sq_sqrt (show 0 ≤ lam i by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hsum hC,
    mul_pos (sub_pos.mpr hsqrt) hpos]

/-- G4's enlarged section at one index cannot contain a zero-sum tuple once
the explicit margin is below `λ`. -/
theorem G4_log_section_obstruction (s : Window.Sequence) (hs : s.Base) (i S : ℕ)
    (σ C : ℝ) (hσ : 0 < σ) (hσvar : σ ^ 2 ≤ 2 / ((s.params i).r : ℝ))
    (hC : 0 ≤ C) (hS : 0 < S)
    (hmargin : C * (Real.log (2 + S) + 1 + Real.log (2 + S)) +
      2 * Real.sqrt S < (s.params i).lam) :
    let a := s.params i
    let L := a.r * S
    let x := Real.log (2 + S)
    let e (y : ℕ) := C * (x + 1 + Real.log (2 + (min y (a.n - y) : ℕ) / (a.r : ℝ)))
    let f (y : ℕ) := C * Real.log (1 + (min y (a.n - y) : ℕ) / (L : ℝ))
    let B : Set (Vec a.n) := {w | w ∈ endPrefixSpan a.n L ∧ ‖w‖ ≤ 1}
    let E := enlargedSection (gaussianSection (s.family i) a.p σ e) (correctionVec a.n σ f) B
    ∀ g : Fin a.r → Vec a.n, (∀ j, g j ∈ E) → ∑ j, g j ≠ 0 := by
  intro a L x e f B E
  obtain ⟨hValid, _, _, _, _, _, _⟩ := hs.1 i
  have hr : 0 < a.r := lt_of_lt_of_le (by decide : 0 < 3) hValid.1
  have hn : 0 < a.n := by
    obtain ⟨_, ht, htd⟩ := hValid
    exact (Nat.zero_lt_one.trans_le ht).trans_le ((Nat.le_add_right _ _).trans htd)
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.mul_pos hr hS
  have hquot : (L : ℝ) / (a.r : ℝ) = S := by
    dsimp [L]
    rw [Nat.cast_mul, mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast hr.ne')]
  apply G4_zero_sum_obstruction s hs i σ _ hmargin E
  have hbudget := gaussianSection_log_budget (S := S) (s.family i) a.p σ C x (L : ℝ)
    hn hr hσ hσvar hC hL
  dsimp only at hbudget
  rw [hquot] at hbudget
  exact hbudget

end Diffuse
