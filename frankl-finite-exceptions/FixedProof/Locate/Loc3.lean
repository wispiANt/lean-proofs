module

public import FixedProof.Locate.Loc1
public import FixedProof.Locate.Loc2
public import FixedProof.Locate.Block2

@[expose] public section

/-!
# Theorem 56: the errors of Lemma 55 in the regime are `O(θ)`
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

lemma err_le {θ z Cs A K γ η B τ b β e l v : ℝ} (θ0 : 0 ≤ θ) (θz : θ ≤ z) (z1 : z ≤ 1) (z2 : z ^ 2 ≤ θ) (pz : pw z ≤ θ)
    (Cs0 : 0 ≤ Cs) (A0 : 0 ≤ A) (K0 : 0 ≤ K) (hγ : γ = Cs * θ) (hη : η = Cs * θ) (hB : B = A * z) (τ0 : 0 ≤ τ) (hτ : τ ≤ Cs * z)
    (hb : b = K * z) (hβ : β ≤ 384 * K ^ 2 * θ) (he : e = θ) (l0 : 0 ≤ l) (hl : l ≤ 3 * z) (v0 : 0 ≤ v) (hv : v ≤ z) :
    γ + θ + β + e + b ^ 2 + pw b + η + pw (γ + θ + η + B) + (γ + θ + η + B) ^ 2 + l * (τ + v + √(pw (τ + θ + B))) ≤
      (2 * Cs + 2 + 384 * K ^ 2 + K ^ 2 + pw K + pw (2 * Cs + 1 + A) + (2 * Cs + 1 + A) ^ 2 + 3 * (Cs + 1) +
        3 * √(pw (Cs + 1 + A))) * θ := by
  have z0 : 0 ≤ z := θ0.trans θz
  set K1 := 2 * Cs + 1 + A with hK1
  set K2 := Cs + 1 + A with hK2
  have K10 : 0 ≤ K1 := by positivity
  have K20 : 0 ≤ K2 := by positivity
  have hS : γ + θ + η + B ≤ K1 * z := by rw [hγ, hη, hB, hK1]; nlinarith [mul_le_mul_of_nonneg_left θz Cs0]
  have S0 : 0 ≤ γ + θ + η + B := by rw [hγ, hη, hB]; positivity
  have h1 : pw (γ + θ + η + B) ≤ pw K1 * θ := by
    calc pw (γ + θ + η + B) ≤ pw (K1 * z) := pw_mono S0 hS
      _ = pw K1 * pw z := pw_mul K10
      _ ≤ pw K1 * θ := mul_le_mul_of_nonneg_left pz (pw_nonneg K10)
  have h2 : (γ + θ + η + B) ^ 2 ≤ K1 ^ 2 * θ := by
    calc (γ + θ + η + B) ^ 2 ≤ (K1 * z) ^ 2 := pow_le_pow_left₀ S0 hS 2
      _ = K1 ^ 2 * z ^ 2 := by ring
      _ ≤ K1 ^ 2 * θ := mul_le_mul_of_nonneg_left z2 (by positivity)
  have h3 : b ^ 2 ≤ K ^ 2 * θ := by rw [hb, mul_pow]; exact mul_le_mul_of_nonneg_left z2 (by positivity)
  have h4 : pw b ≤ pw K * θ := by rw [hb, pw_mul K0]; exact mul_le_mul_of_nonneg_left pz (pw_nonneg K0)
  have hT : τ + θ + B ≤ K2 * z := by rw [hB, hK2]; nlinarith
  have T0 : 0 ≤ τ + θ + B := by rw [hB]; positivity
  have h5 : √(pw (τ + θ + B)) ≤ √(pw K2) * √z := by
    rw [← Real.sqrt_mul (pw_nonneg K20)]
    apply Real.sqrt_le_sqrt
    calc pw (τ + θ + B) ≤ pw (K2 * z) := pw_mono T0 hT
      _ = pw K2 * pw z := pw_mul K20
      _ ≤ pw K2 * z := mul_le_mul_of_nonneg_left (by unfold pw; exact mul_le_of_le_one_right z0 (Real.sqrt_le_one.2 z1)) (pw_nonneg K20)
  have h6 : l * (τ + v + √(pw (τ + θ + B))) ≤ 3 * (Cs + 1) * θ + 3 * √(pw K2) * θ := by
    have a1 : l * (τ + v) ≤ 3 * z * ((Cs + 1) * z) := mul_le_mul hl (by nlinarith) (by positivity) (by positivity)
    have a2 : l * √(pw (τ + θ + B)) ≤ 3 * z * (√(pw K2) * √z) := mul_le_mul hl h5 (Real.sqrt_nonneg _) (by positivity)
    have a3 : 3 * z * ((Cs + 1) * z) ≤ 3 * (Cs + 1) * θ := by
      have : 3 * z * ((Cs + 1) * z) = 3 * (Cs + 1) * z ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left z2 (by positivity)
    have a4 : 3 * z * (√(pw K2) * √z) ≤ 3 * √(pw K2) * θ := by
      have : 3 * z * (√(pw K2) * √z) = 3 * √(pw K2) * pw z := by unfold pw; ring
      rw [this]; exact mul_le_mul_of_nonneg_left pz (by positivity)
    have : l * (τ + v + √(pw (τ + θ + B))) = l * (τ + v) + l * √(pw (τ + θ + B)) := by ring
    linarith
  rw [hγ, hη, he] at *
  have : Cs * θ + θ + β + θ + b ^ 2 + pw b + Cs * θ + pw (Cs * θ + θ + Cs * θ + B) + (Cs * θ + θ + Cs * θ + B) ^ 2 +
      l * (τ + v + √(pw (τ + θ + B))) ≤ Cs * θ + θ + 384 * K ^ 2 * θ + θ + K ^ 2 * θ + pw K * θ + Cs * θ + pw K1 * θ + K1 ^ 2 * θ +
      (3 * (Cs + 1) * θ + 3 * √(pw K2) * θ) := by linarith
  linarith

lemma final_arith {EF EF1 tgt κ L1 Lt l θ Cbl Cb Cerr R err : ℝ} (θ0 : 0 ≤ θ) (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1 / 2)
    (htgt : tgt = 1 / 2 - κ * L1) (lo : tgt - Cbl * θ ≤ EF) (mono : EF ≤ EF1) (up : EF1 ≤ 1 / 2 - κ * l + Cb * err)
    (herr : err ≤ Cerr * θ) (Cb0 : 0 ≤ Cb) (Cbl0 : 0 ≤ Cbl) (s1 : 0 ≤ Lt - L1) (s2 : Lt - l ≤ 4 * (R + 1) * θ) (R0 : 0 ≤ R) (Cerr0 : 0 ≤ Cerr) :
    |EF - tgt| ≤ (2 * (R + 1) + Cb * Cerr + Cbl) * θ ∧ EF1 - EF ≤ (2 * (R + 1) + Cb * Cerr + Cbl) * θ := by
  have h1 : κ * (L1 - l) ≤ κ * (4 * (R + 1) * θ) := mul_le_mul_of_nonneg_left (by linarith) κ0
  have h2 : κ * (4 * (R + 1) * θ) ≤ 1 / 2 * (4 * (R + 1) * θ) := mul_le_mul_of_nonneg_right κ1 (by positivity)
  have h3 : Cb * err ≤ Cb * (Cerr * θ) := mul_le_mul_of_nonneg_left herr Cb0
  have h4 : 0 ≤ Cbl * θ := mul_nonneg Cbl0 θ0
  have h5 : 0 ≤ (2 * (R + 1)) * θ := by positivity
  have h6 : 0 ≤ Cb * (Cerr * θ) := by positivity
  subst htgt
  have e1 : κ * (L1 - l) = κ * L1 - κ * l := by ring
  have e2 : (2 * (R + 1) + Cb * Cerr + Cbl) * θ = 2 * (R + 1) * θ + Cb * (Cerr * θ) + Cbl * θ := by ring
  have e3 : 1 / 2 * (4 * (R + 1) * θ) = 2 * (R + 1) * θ := by ring
  rw [e2]
  constructor
  · rw [abs_le]; constructor <;> linarith
  · linarith

end Locate
