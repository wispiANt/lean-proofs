module

public import FixedProof.Locate.NbdMean
public import FixedProof.Locate.Tilt0

@[expose] public section

/-!
# From the numbers `Data` to the regime `Reg` of §17, with `θ = 1/√w`, `q = (2t+u+r)/n`, `p₀ = 1/r`
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

/-- the share of designated labels -/
noncomputable def dq {r : ℕ} (x : Last.Data r) : ℝ := ((2 * x.t + x.u + r : ℕ) : ℝ) / x.n

theorem data_reg {r : ℕ} (hr : 3 ≤ r) (x : Last.Data r) (hw : 8 * (x.t : ℝ) ≤ x.w) (hwr : 4 * (r : ℝ) ≤ x.w)
    (h3 : ((x.t : ℝ) + r) ^ 3 ≤ x.w) : Reg r x.n x.d x.t x.u (1 / r) (dq x) (1 / √x.w) := by
  obtain ⟨hn, ht, hu, hw0, e⟩ := data_reals x
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hwn := LastClose.data_w_le_half_n x
  have pe := LastClose.data_p_ge x
  have pl := LastClose.data_p_le_three_eighths hr x hw
  have hp : x.p = x.d / x.n := rfl
  have ue := LastClose.data_u_real x
  -- 2t + u = n t / w ≤ n / 8
  have a1 : 2 * (x.t : ℝ) + x.u ≤ x.n / 8 := by
    have : (x.w : ℝ) * (2 * x.t + x.u) ≤ x.w * (x.n / 8) := by rw [e]; nlinarith
    exact le_of_mul_le_mul_left this hw0
  have a2 : (r : ℝ) ≤ x.n / 8 := by linarith
  have hq : dq x = (2 * x.t + x.u + r) / x.n := by unfold dq; push_cast; ring
  have q1 : dq x ≤ 1 / 4 := by rw [hq, div_le_iff₀ hn]; linarith
  have qθ : dq x ≤ (x.t + r) / x.w := by
    rw [hq, div_le_div_iff₀ hn hw0]
    have : (2 * (x.t : ℝ) + x.u) * x.w = x.n * x.t := by linarith
    nlinarith
  have w1 : (1 : ℝ) ≤ x.w := by linarith
  have q0 : 0 ≤ dq x := by rw [hq]; positivity
  refine ⟨by have := ue; exact_mod_cast (by
      have h1 : ((x.u : ℕ) : ℝ) + x.n = r * x.d := ue
      exact_mod_cast (show ((r * x.d : ℕ) : ℝ) = ((x.n + x.u : ℕ) : ℝ) by push_cast; linarith)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : ((2 * (x.u + x.t) + r : ℕ) : ℝ) ≤ ((r * x.d : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · rw [← hp]; linarith
  · rw [← hp]; have : 1 / (r : ℝ) ≤ 1 / 3 := by gcongr
    linarith
  · have : (16 : ℝ) ≤ x.n := by linarith
    exact_mod_cast this
  · rw [hq]; field_simp; push_cast; rfl
  · linarith
  · positivity
  · rw [div_le_one (by positivity)]; exact Real.one_le_sqrt.2 w1
  · rw [div_pow, show (1 : ℝ) ^ 4 = 1 by norm_num, show (√x.w) ^ 4 = x.w ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hw0.le]]
    calc dq x ^ 3 ≤ ((x.t + r) / x.w) ^ 3 := pow_le_pow_left₀ q0 qθ 3
      _ = (x.t + r) ^ 3 / x.w ^ 3 := by rw [div_pow]
      _ ≤ x.w / x.w ^ 3 := by gcongr
      _ = 1 / x.w ^ 2 := by field_simp

lemma dq_le {r : ℕ} (x : Last.Data r) : dq x ≤ (x.t + r) / x.w := by
  obtain ⟨hn, ht, hu, hw0, e⟩ := data_reals x
  have hwn := LastClose.data_w_le_half_n x
  have hq : dq x = (2 * x.t + x.u + r) / x.n := by unfold dq; push_cast; ring
  rw [hq, div_le_div_iff₀ hn hw0]
  have : (2 * (x.t : ℝ) + x.u) * x.w = x.n * x.t := by linarith
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  nlinarith
