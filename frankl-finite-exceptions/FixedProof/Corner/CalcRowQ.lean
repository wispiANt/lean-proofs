module

public import FixedProof.Corner.CalcRowC
public import FixedProof.Corner.CalcTDef

@[expose] public section

/-! Lemma 11 (a) in the sharp form used by the descent: `row_Q`. -/
open Finset
namespace Corner
variable {r : ℕ}

theorem Dat.ts2 (P : Dat r) (w2 : 2 ≤ P.w) : 2 * P.w * P.ts ≤ P.chi := by
  have w0 : 0 < P.w := by linarith
  have e : P.ts = P.chi * (P.w ^ 38)⁻¹ := by rw [Dat.ts, Dat.chi, ← mul_inv, ← pow_add]
  have h : 2 * P.w ≤ P.w ^ 38 := by
    calc 2 * P.w ≤ P.w * P.w := by nlinarith
      _ = P.w ^ 2 := by ring
      _ ≤ P.w ^ 38 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h1 : 2 * P.w / P.w ^ 38 ≤ 1 := div_le_one_of_le₀ h (by positivity)
  have ch : 0 ≤ P.chi := by rw [Dat.chi]; positivity
  have : 2 * P.w * P.ts = P.chi * (2 * P.w / P.w ^ 38) := by rw [e]; ring
  rw [this]
  calc P.chi * (2 * P.w / P.w ^ 38) ≤ P.chi * 1 := mul_le_mul_of_nonneg_left h1 ch
    _ = P.chi := mul_one _

set_option linter.constructorNameAsVariable false in
/-- Lemma 11 (a), with `𝓔 ≥ 0` dropped: `-χ W ≤ 𝒬` and `D_* 𝒬 ≤ (1 + Cη) e W + χ W` -/
theorem row_Q (r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ Ev r fun P => ∀ s D u v z l, P.Row s D u v z l →
    -(P.chi * P.W s D z) ≤ P.Qrow s D u z ∧
    (1 / (s : ℝ) + 1 / ((P.n - s : ℕ) : ℝ)) / P.v * P.Qrow s D u z ≤
      (1 + C * P.et) * (1 - l) * P.W s D z + C * P.chi * P.W s D z := by
  obtain ⟨K, K₂, M, C, B, hK, hK₂, hM, hC, hB, H⟩ := rw_ev r
  refine ⟨3 * B, by linarith, H.imp fun P ⟨_, hBe, e3, ew, H⟩ => fun s D u v z l row => ?_⟩
  obtain ⟨R, RB⟩ := H s D u v z l row
  have sm := R.pu.wf.sm
  have w0 := sm.w0
  have e0 : 0 ≤ P.et := by nlinarith
  have w3 : 3 ≤ P.w := by nlinarith
  have t2 := P.ts2 (by linarith)
  have ts0 : 0 < P.ts := by rw [Dat.ts]; positivity
  have ts1 : 2 * P.ts ≤ P.chi := by nlinarith
  have A0 := R.nb.pos
  set A := P.W s D z with hA
  have eQ : P.Qrow s D u z = P.Qu s D u z := rfl
  rw [eQ]
  have q0 := RB.q0
  have ta : P.ta s D z = P.ts * A := rfl
  rw [Dat.Qp, ta] at q0
  constructor
  · have : 2 * P.w * (P.ts * A) ≤ P.chi * A := by
      have := mul_le_mul_of_nonneg_right t2 A0.le
      linarith
    linarith
  · have m := (abs_le.1 RB.main).2
    have E0 := RB.e0
    have hD : (1 / (s : ℝ) + 1 / ((P.n - s : ℕ) : ℝ)) / P.v = P.Ds s := rfl
    rw [hD]
    have Bp : 0 ≤ B * P.et := by positivity
    have tc : B * P.ts * A ≤ B * P.chi * A := by
      have : P.ts ≤ P.chi := by linarith
      have := mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ B)
      exact mul_le_mul_of_nonneg_right this A0.le
    have cA : 0 ≤ B * P.chi * A := by have : 0 ≤ P.chi := by linarith
                                      positivity
    rcases le_total l 1 with hl | hl
    · rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - l)] at m
      have eA : 0 ≤ B * P.et * ((1 - l) * A) := mul_nonneg Bp (mul_nonneg (by linarith) A0.le)
      have : B * (P.et * (1 - l) + P.ts) * A = B * P.et * ((1 - l) * A) + B * P.ts * A := by ring
      have : (1 + 3 * B * P.et) * (1 - l) * A + 3 * B * P.chi * A
          = (1 - l) * A + 3 * (B * P.et * ((1 - l) * A)) + 3 * (B * P.chi * A) := by ring
      linarith
    · rw [abs_of_nonpos (by linarith : 1 - l ≤ 0)] at m
      have l1 := RB.l1
      have d0 : 0 ≤ l - 1 := by linarith
      -- `B η (l - 1) ≤ l - 1 ≤ B τ`
      have g1 : B * P.et * (l - 1) ≤ B * P.ts := by
        have : B * P.et * (l - 1) ≤ 1 * (l - 1) := mul_le_mul_of_nonneg_right hBe d0
        linarith
      have g2 : B * P.et * (l - 1) * A ≤ B * P.ts * A := mul_le_mul_of_nonneg_right g1 A0.le
      have g3 : 5 * (B * P.ts * A) ≤ 3 * (B * P.chi * A) := by
        have : 5 * P.ts ≤ 3 * P.chi := by linarith
        have := mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ B)
        have := mul_le_mul_of_nonneg_right this A0.le
        linarith
      have : B * (P.et * -(1 - l) + P.ts) * A = B * P.et * (l - 1) * A + B * P.ts * A := by ring
      have : (1 + 3 * B * P.et) * (1 - l) * A + 3 * B * P.chi * A
          = (1 - l) * A - 3 * (B * P.et * (l - 1) * A) + 3 * (B * P.chi * A) := by ring
      linarith
end Corner
