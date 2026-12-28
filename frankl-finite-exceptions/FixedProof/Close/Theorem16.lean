module

public import FixedProof.Close

@[expose] public section

open Finset

namespace LastClose

open HalfBound (Phi)
open scoped RealInnerProductSpace

variable {r : ℕ}

private lemma inv_range (hr : 3 ≤ r) : 0 < 1 / (r : ℝ) ∧ 1 / (r : ℝ) < 1 / 2 := by
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  exact ⟨by positivity, one_div_lt_one_div_of_lt (by norm_num) (by linarith)⟩

/-- **Lemma 14**, second part. -/
theorem lam_width (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) (hwr : 4 * (r : ℝ) ≤ x.w) {m : ℕ}
    (hm : |(m : ℝ) - x.w| ≤ r) : lam x m - 1 ≤ 4 * (r : ℝ) ^ 2 / x.w ^ 2 :=
  lam_m_sub_one_le hr x hw hwr hm

/-- **Lemma 14**, first part: `λ_j ≥ 1`, and the projection of `U_j` to the orthogonal complement of `U_m`. -/
theorem projection_width (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) (hwr : 4 * (r : ℝ) ≤ x.w) {m j : ℕ}
    (hm : |(m : ℝ) - x.w| ≤ r) (h0 : 0 < j) (hn : j < x.n) : 1 ≤ lam x j ∧
    ‖unitPref x.n j - ⟪unitPref x.n j, unitPref x.n m⟫ • unitPref x.n m‖ ≤
      2 * √(r : ℝ) * ((lam x j - 1) ^ (1 / 4 : ℝ) + x.w ^ (-(1 / 2 : ℝ))) :=
  ⟨lam_ge_one hr x hw h0 hn, proj_unitPref_le hr x hw hwr hm h0 hn⟩

/-- **Theorem 15 (C1).** `C` and `c` depend only on `r` and `C₁`. -/
theorem close_block (hr : 3 ≤ r) {C₁ : ℝ} (hC₁ : 0 < C₁) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (x : Last.Data r) (F : Finset (Finset (Fin x.n))) (K : ℕ),
      x.z ^ 2 ≤ C₁ * Real.log x.t →
      Real.log (2 * x.w) / x.t * (1 + x.z) ^ 2 ≤ c → 1 / c ≤ x.w → 8 * (x.t : ℝ) ≤ x.w →
      Last.Sized x.d F → Last.Feasible r x.t F → Last.Shifted F → |(x.m K : ℝ) - x.w| ≤ r →
      (Last.block x.n x.d (x.m K) K).card ≤ F.card →
      ((symmDiff F (Last.block x.n x.d (x.m K) K)).card : ℝ) ≤
        C * (Real.log (2 * x.w) / x.t) ^ (1 / 4 : ℝ) * (1 + x.z) * (Last.block x.n x.d (x.m K) K).card ∧
      1 / 4 * Phi (-x.z) ≤ (Last.block x.n x.d (x.m K) K).card / (x.n.choose x.d : ℝ) ∧
      (Last.block x.n x.d (x.m K) K).card / (x.n.choose x.d : ℝ) ≤ 4 * Phi (-x.z) := by
  obtain ⟨h0, h1⟩ := inv_range hr
  obtain ⟨C₀, hC₀⟩ := exists_coupling h0 h1
  exact close_of_coupling hr hC₀ le_rfl hC₁

/-- **Theorem 16 (C2).** `c` and `T₀` depend only on `r` and `ξ`. -/
theorem close_threshold (hr : 3 ≤ r) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ∃ c T₀ : ℝ, 0 < c ∧ 0 < T₀ ∧ ∀ x : Last.Data r, T₀ ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) →
      (∀ (t : ℕ) (F : Finset (Finset (Fin x.n))), (x.t : ℝ) / 2 ≤ t →
        Last.Sized x.d F → Last.Feasible r t F → Last.Shifted F →
        (F.card : ℝ) / x.n.choose x.d ≤ 1 / 2 + Real.exp (-(c * (x.t : ℝ) ^ ξ))) ∧
      ∀ (K : ℕ) (F : Finset (Finset (Fin x.n))), |(x.m K : ℝ) - x.w| ≤ r →
        Last.Sized x.d F → Last.Feasible r x.t F → Last.Shifted F →
        (Last.block x.n x.d (x.m K) K).card ≤ F.card →
        ∃ a : Fin x.n → ℝ, Monotone a ∧ ∑ i, a i = 0 ∧ ∑ i, a i ^ 2 = 1 ∧
          (∀ i, |a i| ≤ Real.exp (-(c * (x.t : ℝ) ^ ξ))) ∧
          ((symmDiff F (thr x.d a)).card : ℝ) / x.n.choose x.d ≤ Real.exp (-(c * (x.t : ℝ) ^ ξ)) := by
  obtain ⟨h0, h1⟩ := inv_range hr
  obtain ⟨C₀, hC₀⟩ := exists_coupling h0 h1
  exact theorem16_of_coupling hr hC₀ le_rfl hξ0 hξ1

end LastClose
