module

import all Mathlib.Basic.Real.Basic
public import FixedProof.Locate.LocFamily

@[expose] public section

/-! Theorem 56, with uniform bounds and all three limits. -/

open Finset LastTools LastClose

namespace Locate

/-- **Theorem 56**. Includes the mean and neighborhood bounds of the core. -/
theorem location_full {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ∃ C T₀ : ℝ, 0 < C ∧
    (∀ (x : Last.Data r) (K : ℕ) (F : Finset (Finset (Fin x.n))),
      T₀ ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) → |(x.m K : ℝ) - x.w| ≤ r →
      Last.Sized x.d F → Last.Feasible r x.t F → Last.Shifted F →
      (Last.block x.n x.d (x.m K) K).card ≤ F.card →
      |E x.d (Last.ind F) - (1 / 2 - phi 0 * lamT x.n (x.t - 1) x.u / (r * sig x))| ≤ C / √x.w ∧
      E x.d (Last.ind (nb F)) - E x.d (Last.ind F) ≤ C / √x.w ∧
      (∀ y, |dir x.d (Last.ind F) y| ≤ C / √x.w) ∧
      E x.d (famD F (dir x.d (Last.ind F))) ≤ C / √x.w) ∧
    ∀ ε > 0, ∃ T δ : ℝ, 0 < δ ∧
      ∀ (x : Last.Data r) (K : ℕ) (F : Finset (Finset (Fin x.n))),
        T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) → |(x.m K : ℝ) - x.w| ≤ r →
        Last.Sized x.d F → Last.Feasible r x.t F → Last.Shifted F →
        (Last.block x.n x.d (x.m K) K).card ≤ F.card →
        |knorm x.d (Last.ind F) - sig x * phi 0| ≤ ε ∧
        ((symmDiff F (Last.block x.n x.d (x.m K) K)).card : ℝ) / x.n.choose x.d ≤ ε ∧
        ∀ j : ℕ, |j / x.w - 1| ≤ δ →
          ‖(WithLp.toLp 2 (dir x.d (Last.ind F)) : Eucl x.n) + unitPref x.n j‖ ≤ ε := by
  obtain ⟨C₁, T₁, C₁0, H₁⟩ := location hr hξ0 hξ1
  obtain ⟨C₂, D, T₂, C₂0, D0, hT₂, H₂⟩ := location_tilts hr hξ0 hξ1 zero_lt_one
  refine ⟨max C₁ (C₂ / D), max T₁ T₂, C₁0.trans_le (le_max_left _ _), ?_, location_limits hr hξ0 hξ1⟩
  intro x K F ht hl hm hs hf hsh hcard
  have ht₁ := (le_max_left _ _).trans ht
  have ht₂ := (le_max_right _ _).trans ht
  obtain ⟨hμ, hn, hτ⟩ := H₁ x K F ht₁ hl hm hs hf hsh hcard
  obtain ⟨_, ha, _, _, H⟩ := H₂ x K F ht₂ hl hm hs hf hsh hcard
  have hw := Real.sqrt_pos.2 (data_w_pos x)
  have hm₁ : C₁ / √x.w ≤ max C₁ (C₂ / D) / √x.w :=
    div_le_div_of_nonneg_right (le_max_left _ _) hw.le
  refine ⟨hμ.trans hm₁, hn.trans hm₁, fun y => (hτ y).trans hm₁, ?_⟩
  let l := lamT x.n (x.t - 1) x.u
  have t1 : (1 : ℝ) ≤ x.t := by exact_mod_cast x.ht
  have e : ((x.t - 1 : ℕ) : ℝ) = x.t - 1 := Nat.cast_sub x.ht
  have fit : (∑ y, mpart x.n x.u l (dir x.d (Last.ind F)) y) ≤ (x.t - 1 : ℕ) := by
    simpa only [mpart, l, e] using tilt_sum_le (T := (x.t : ℝ) - 1) (u := (x.u : ℝ))
      (data_n_pos x) ha.sum ha.norm (by linarith) (by positivity)
  have hl₃ : l ≤ 3 * (x.t * (1 / √x.w)) := by
    have hh := lamT_sub x (T := (x.t : ℝ) - 1) (by linarith) (by linarith)
    rw [mul_one_div]
    have hUpper : lamT x.n x.t x.u ≤ 2 * ((x.t : ℝ) / √x.w) := by
      rw [← mul_div_assoc]
      exact lamT_le x
    dsimp [l]
    linarith [hh.1, hUpper, show (0 : ℝ) ≤ x.t / √x.w by positivity]
  have h := H l lamT_nonneg hl₃ fit
  change D * E x.d (famD F (dir x.d (Last.ind F))) + _ * (l - l) ≤ _ at h
  rw [sub_self, mul_zero, add_zero] at h
  have hh : E x.d (famD F (dir x.d (Last.ind F))) ≤ (C₂ * (1 / √x.w)) / D := by
    apply (le_div_iff₀ D0).2
    simpa only [mul_comm] using h
  rw [show C₂ * (1 / √x.w) / D = (C₂ / D) / √x.w by ring] at hh
  exact hh.trans (div_le_div_of_nonneg_right (le_max_right _ _) hw.le)

end Locate
