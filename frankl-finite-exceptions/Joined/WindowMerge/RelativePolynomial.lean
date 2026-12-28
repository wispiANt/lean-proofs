module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace WindowMerge

theorem relative_error_polynomial (B a σ τ θ c X Y s : ℝ) (q : ℕ)
    (hB : 2 ≤ B) (ha : a ≤ B) (_ha₀ : 0 ≤ a) (hσ : 0 < σ) (hσa : σ ≤ a)
    (hσ' : 1/σ ≤ B) (hτ : 0 ≤ τ) (hθ : |θ| ≤ B^2) (hc : |c| ≤ B^2)
    (hX : X ≤ 3*a) (hY : Y ≤ a) (hY₀ : 0 ≤ Y) (hs : |s| ≤ B)
    (hq : (q:ℝ) ≤ B) (hpow : (2:ℝ)^(2*q) ≤ B)
    (hsmall : 100000000*B^20*τ ≤ 1) :
    let b := 14*σ*|θ|^3*τ
    let c₂ := σ*θ^2+8*b
    let A := (1+4*τ+2*Real.sqrt X)*(208*c^2+|θ|+1)
    let H := A*(1+c₂)+14*σ*|θ|^3
    let D := max (16*(2^(2*q)-1)*c^2*Y) ((q:ℝ)*s^2/σ+a*(2*q*θ)^2)
    2*|c| *τ ≤ 1/64 ∧ 8*|θ| *τ ≤ 1 ∧
    2*(2^(2*q)-1)*c^2*τ^2 ≤ 1 ∧ 2*q*|θ| *τ ≤ 1 ∧
    12*q*(2*B*τ) ≤ 1 ∧ 2*H*(2*B*τ)*D ≤ 1 ∧ q*H*(2*B*τ) ≤ 1/2 ∧
    2*q*H*(2*B*τ) ≤ 880000*B^14*τ := by
  intro b c₂ A H D
  have hB₁ : 1 ≤ B := by linarith
  have hB₀ : 0 < B := by linarith
  have hmono (i j : ℕ) (h : i ≤ j) := pow_le_pow_right₀ hB₁ h
  have h1 (i : ℕ) : 1 ≤ B^i := one_le_pow₀ hB₁
  have hsm (i : ℕ) (hi : i ≤ 20) : 100000000*B^i*τ ≤ 1 := by
    refine le_trans ?_ hsmall
    gcongr
  have ht : τ ≤ 1 := by nlinarith [hsm 0 (by decide)]
  have hσB := hσa.trans ha
  have hs₂ : s^2 ≤ B^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hs 2
  have hθ₂ : θ^2 ≤ B^4 := by
    simpa [← pow_mul] using pow_le_pow_left₀ (abs_nonneg _) hθ 2
  have hc₂ : c^2 ≤ B^4 := by
    simpa [← pow_mul] using pow_le_pow_left₀ (abs_nonneg _) hc 2
  have hroot : Real.sqrt X ≤ 2*B :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have hA : A ≤ 1890*B^5 := by
    have h₁ : 1+4*τ+2*Real.sqrt X ≤ 9*B := by linarith
    have h₂ : 208*c^2+|θ|+1 ≤ 210*B^4 := by
      linarith [hmono 2 4 (by decide),h1 4]
    exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)
  have hθ₃ : 14*σ*|θ|^3 ≤ 14*B^7 := by
    calc
      _ ≤ 14*B*(B^2)^3 := by gcongr
      _ = _ := by ring
  have hb : b ≤ 14*B^7 := by
    unfold b
    exact (mul_le_of_le_one_right (by positivity) ht).trans hθ₃
  have hc' : 1+c₂ ≤ 115*B^7 := by
    have h : σ*θ^2 ≤ B*B^4 := by gcongr
    unfold c₂
    linarith [hmono 5 7 (by decide),h1 7]
  have hb₀ : 0 ≤ b := by unfold b; positivity
  have hc₀ : 0 ≤ c₂ := by unfold c₂; positivity
  have hH₀ : 0 ≤ H := by unfold H A; positivity
  have hH : H ≤ 220000*B^12 := by
    unfold H
    refine (add_le_add (mul_le_mul hA hc' (by positivity) (by positivity)) hθ₃).trans ?_
    linarith [hmono 7 12 (by decide),h1 12]
  have hp₀ : 0 ≤ (2:ℝ)^(2*q)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hp : (2:ℝ)^(2*q)-1 ≤ B := by linarith
  have hY' := hY.trans ha
  have hD : D ≤ 21*B^7 := by
    apply max_le
    · calc
        _ ≤ 16*B*B^4*B := by gcongr
        _ ≤ _ := by linarith [hmono 6 7 (by decide),h1 7]
    · rw [div_eq_mul_one_div,mul_pow (2*(q:ℝ)) θ]
      calc
        _ ≤ B*B^2*B+B*((2*B)^2*B^4) := by gcongr
        _ ≤ _ := by linarith [hmono 4 7 (by decide),h1 7]
  have hfinal : 2*q*H*(2*B*τ) ≤ 880000*B^14*τ := by
    calc
      _ ≤ 2*B*(220000*B^12)*(2*B*τ) := by gcongr
      _ = _ := by ring
  refine ⟨?_,?_,?_,?_,?_,?_,?_,hfinal⟩
  · calc
      _ ≤ 2*B^2*τ := by gcongr
      _ ≤ _ := by linarith [hsm 2 (by decide)]
  · calc
      _ ≤ 8*B^2*τ := by gcongr
      _ ≤ _ := by linarith [hsm 2 (by decide)]
  · have ht' : τ^2 ≤ τ := by nlinarith
    calc
      _ ≤ 2*B*B^4*τ := by gcongr
      _ ≤ _ := by linarith [hsm 5 (by decide)]
  · calc
      _ ≤ 2*B*B^2*τ := by gcongr
      _ ≤ _ := by linarith [hsm 3 (by decide)]
  · calc
      _ ≤ 12*B*(2*B*τ) := by gcongr
      _ ≤ _ := by linarith [hsm 2 (by decide)]
  · calc
      _ ≤ 2*H*(2*B*τ)*(21*B^7) := mul_le_mul_of_nonneg_left hD (by positivity)
      _ ≤ 2*(220000*B^12)*(2*B*τ)*(21*B^7) := by gcongr
      _ ≤ _ := by linarith [hsm 20 (by decide)]
  · linarith [hsm 14 (by decide)]
end WindowMerge
