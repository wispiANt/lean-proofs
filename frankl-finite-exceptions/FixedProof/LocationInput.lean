module

import all Mathlib.Basic.Real.Basic
public import FixedProof.Locate.Location
public import FixedProof.Locate.Asymptotic
public import FixedProof.Locate.BlockAtom
public import FixedProof.Step.Main

@[expose] public section

/-! The initial cut in range (III), from Theorem 56 and the block density in Lemma 50. -/

open Finset
open scoped Pointwise
open LastTools LastClose

namespace Last

set_option maxHeartbeats 1500000 in
/-- The close-block input of Proposition 37 in the logarithmically large range.
Theorem 56 measures the symmetric difference relative to the whole slice;
Lemma 50 bounds the reference block below by a quarter of that slice. -/
theorem initial_cut_of_location {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (γ : ℝ) (hγ : 0 < γ) :
    ∃ T : ℕ, ∀ x : Situation r, T ≤ x.t →
      (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) → ∃ K : ℕ, x.Near γ K := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  obtain ⟨Tlog, _, logBound⟩ := Locate.pow64_of_log hξ0
  obtain ⟨_, _, _, _, location⟩ := Locate.location_full hr hξ0 hξ1
  obtain ⟨Tloc, _, _, location⟩ := location (γ / 4) (by positivity)
  obtain ⟨C, C0, density⟩ := Locate.block_density hr
  let B := max Tlog (max Tloc (max 8 (max (4 * r + r / γ + 1 / γ) (4 * (C + 2)))))
  refine ⟨⌈B⌉₊, fun x ht hl => ?_⟩
  have Bt : B ≤ (x.t : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast ht)
  have logt : Tlog ≤ (x.t : ℝ) := (le_max_left _ _).trans Bt
  have locT : Tloc ≤ (x.t : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans Bt)
  have t8 : (8 : ℝ) ≤ x.t :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans Bt))
  have part : 4 * (r : ℝ) + r / γ + 1 / γ ≤ x.t :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans Bt)))
  have bigC : 4 * (C + 2) ≤ (x.t : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans Bt)))
  have t1 := x.t_real
  have t0 : (0 : ℝ) < x.t := by linarith
  have w64 := logBound x.t x.w logt x.w_pos hl
  have w3 : (x.t : ℝ) ^ 3 ≤ x.w := (pow_le_pow_right₀ t1 (by norm_num)).trans w64
  have w4 : (x.t : ℝ) ^ 4 ≤ x.w := (pow_le_pow_right₀ t1 (by norm_num)).trans w64
  have tw : (x.t : ℝ) ≤ x.w := (le_self_pow₀ t1 (by norm_num)).trans w3
  have w8 : 8 * (x.t : ℝ) ≤ x.w := by
    have h := t8.trans (le_self_pow₀ t1 (by norm_num : (2 : ℕ) ≠ 0))
    calc
      8 * (x.t : ℝ) ≤ (x.t : ℝ) ^ 2 * x.t := mul_le_mul_of_nonneg_right h t0.le
      _ = (x.t : ℝ) ^ 3 := by ring
      _ ≤ x.w := w3
  have w4r : 4 * (r : ℝ) ≤ x.w := by
    linarith only [part, tw, show 0 ≤ (r : ℝ) / γ by positivity, show 0 ≤ 1 / γ by positivity]
  have γt : 1 ≤ γ * (x.t : ℝ) := by
    have h : 1 / γ ≤ (x.t : ℝ) := by linarith only [part, r0, show 0 ≤ (r : ℝ) / γ by positivity]
    rw [div_le_iff₀ hγ] at h
    linarith only [h]
  have γw : (r : ℝ) ≤ γ * x.w := by
    have h : (r : ℝ) / γ ≤ x.w := by linarith only [part, tw, r0, show 0 ≤ 1 / γ by positivity]
    rw [div_le_iff₀ hγ] at h
    linarith only [h]
  have wt2 : (x.t : ℝ) ^ 2 ≤ x.w := (pow_le_pow_right₀ t1 (by norm_num)).trans w4
  have hsmall : x.h ≤ γ := by
    have h1 : (x.t : ℝ) ≤ (r : ℝ) * x.w * γ := by
      calc
        (x.t : ℝ) = x.t * 1 := by ring
        _ ≤ (x.t : ℝ) * (γ * x.t) := mul_le_mul_of_nonneg_left γt t0.le
        _ = (x.t : ℝ) ^ 2 * γ := by ring
        _ ≤ x.w * γ := mul_le_mul_of_nonneg_right wt2 hγ.le
        _ ≤ r * x.w * γ := by
          have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ r by linarith) x.w_pos.le
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h hγ.le
    rw [x.t_eq] at h1
    exact le_of_mul_le_mul_left (by nlinarith only [h1]) (mul_pos r0 x.w_pos)
  obtain ⟨K, km, mk, kn⟩ := first_width hr x.toData tw
  have wm : |(x.m K : ℝ) - x.w| ≤ r := by
    rw [abs_le]
    exact ⟨by linarith only [mk], by linarith only [km, r0]⟩
  have hb : (block x.n x.d (x.m K) K).card ≤ x.F.card :=
    x.largest.2.2 _ (block_sized _ _ _ _) (block_feasible rfl kn)
  have cl := (location x.toData K x.F locT hl wm x.largest.1 x.largest.2.1 x.shifted hb).2.1
  have s0 := Real.sqrt_pos.mpr x.w_pos
  have ts : (x.t : ℝ) ^ 2 ≤ √x.w := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact w4
  have sig0 := (Locate.sig_bounds hr x.toData w8).1
  have sigB := (Locate.sig_bounds hr x.toData w8).2.1
  have lBound : Locate.lamT x.n (x.t - 1 : ℕ) x.u ≤ 2 * (x.t : ℝ) / √x.w := by
    have tsub : ((x.t - 1 : ℕ) : ℝ) = x.t - 1 := Nat.cast_sub x.ht
    rw [tsub]
    have h := (Locate.lamT_sub x.toData (T := (x.t : ℝ) - 1) (by linarith) (by linarith)).1
    exact (sub_nonneg.mp h).trans (Locate.lamT_le x.toData)
  have slope : phi 0 * Locate.lamT x.n (x.t - 1 : ℕ) x.u / (r * sig x.toData) ≤
      2 * (x.t : ℝ) / √x.w := by
    calc
      _ = (phi 0 * Locate.lamT x.n (x.t - 1 : ℕ) x.u) * (1 / (r * sig x.toData)) := by ring
      _ ≤ (1 * (2 * (x.t : ℝ) / √x.w)) * 1 := by
        exact mul_le_mul
          (mul_le_mul (phi_zero_lt.le.trans (by norm_num)) lBound Locate.lamT_nonneg zero_le_one)
          sigB (div_nonneg zero_le_one (mul_nonneg r0.le sig0.le)) (by positivity)
      _ = _ := by ring
  have budget : 2 * (x.t : ℝ) / √x.w + C / √x.w ≤ 1 / 4 := by
    rw [← add_div, div_le_iff₀ s0]
    have C' : 4 * (C + 2) * (x.t : ℝ) ≤ (x.t : ℝ) ^ 2 := by
      simpa only [sq] using mul_le_mul_of_nonneg_right bigC t0.le
    nlinarith only [C', ts, mul_nonneg C0.le (sub_nonneg.mpr t1)]
  have bd : 1 / 4 ≤ ((block x.n x.d (x.m K) K).card : ℝ) / x.n.choose x.d := by
    have error := (abs_le.mp (density x.toData K w8 w4r w3 wm)).1
    have tsub : ((x.t - 1 : ℕ) : ℝ) = (x.t : ℝ) - 1 := by rw [Nat.cast_sub x.ht, Nat.cast_one]
    rw [← tsub] at error
    change -(C / √x.w) ≤ ((block x.n x.d (x.m K) K).card : ℝ) / x.n.choose x.d -
      (1 / 2 - phi 0 * Locate.lamT x.n (x.t - 1 : ℕ) x.u / (r * sig x.toData)) at error
    linarith only [error, slope, budget]
  have choose0 : 0 < (x.n.choose x.d : ℝ) := by
    exact_mod_cast Nat.choose_pos (show x.d ≤ x.n by have := x.htd; omega)
  have rel : ((symmDiff x.F (block x.n x.d (x.m K) K)).card : ℝ) ≤
      γ * (block x.n x.d (x.m K) K).card := by
    rw [div_le_iff₀ choose0] at cl
    rw [le_div_iff₀ choose0] at bd
    calc
      _ ≤ γ / 4 * x.n.choose x.d := cl
      _ = γ * (1 / 4 * x.n.choose x.d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left bd hγ.le
  exact ⟨K, kn, γt, hsmall, wm.trans γw, rel⟩

end Last
