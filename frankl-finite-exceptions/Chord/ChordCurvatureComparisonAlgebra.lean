module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Chord.ChordReciprocalConvexity

@[expose] public section

/-! The two covariance comparisons give a lower bound for the
second signed moment at points with positive variance derivative. -/

open Set

namespace Chord

theorem chord_second_signed_moment_ge
    {V σ₁ σ₂ S₁ S₂ r₁ r₂ : ℝ}
    (hV : 0 ≤ V) (hS : 0 < S₁) (hr : r₁ ≤ 0)
    (hσS : (σ₂/σ₁)*S₁ ≥ S₂) (hSr : (S₂/S₁)*r₁ ≤ r₂) :
    (V*σ₂/σ₁)*r₁ ≤ V*r₂ := by
  have h : S₂/S₁ ≤ σ₂/σ₁ := (div_le_iff₀ hS).mpr hσS
  calc
    _ = V*((σ₂/σ₁)*r₁) := by rw [mul_div_assoc,mul_assoc]
    _ ≤ V*((S₂/S₁)*r₁) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_right h hr) hV
    _ ≤ V*r₂ := mul_le_mul_of_nonneg_left hSr hV

theorem chord_weighted_derivative_nonneg
    {h V D second J R Q k : ℝ} (hh : 0 ≤ h) (hV : 0 < V)
    (hJ : 0 < J) (hD : 0 < D)
    (hE : V*D = -(1+h)*V*R/J)
    (hSecond : V^2*second+2*(V*D) =
      V*D*k+(1+h)*(1+2*h)*V^2*Q/J)
    {κ K : ℝ} (hK : (1+2*h)*K ≤ κ) (hC : κ ≤ k)
    (hQ : K*R ≤ V*Q) :
    0 ≤ V^2*second+2*V*D := by
  have h₁ : (V*D)*κ ≤ (V*D)*k := mul_le_mul_of_nonneg_left hC (mul_nonneg hV.le hD.le)
  have h₂ : (1+h)*(1+2*h)*V*(K*R)/J ≤ (1+h)*(1+2*h)*V*(V*Q)/J :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by positivity)) hJ.le
  have h₃ : -(V*D)*κ ≤ -(V*D)*((1+2*h)*K) :=
    mul_le_mul_of_nonpos_left hK (neg_nonpos.mpr (mul_nonneg hV.le hD.le))
  have he : -(V*D)*((1+2*h)*K) = (1+h)*(1+2*h)*V*(K*R)/J := by
    rw [hE]; ring
  rw [he] at h₃
  have hh := h₃.trans h₂
  have hs := add_le_add h₁ hh
  have he₀ : V*D*κ+(-(V*D)*κ) = 0 := by ring
  have he₁ : V*D*k+(1+h)*(1+2*h)*V*(V*Q)/J = V^2*second+2*V*D := by
    rw [show 2*V*D = 2*(V*D) by ring,hSecond]
    ring
  rwa [he₀,he₁] at hs

theorem chord_positive_weighted_derivative_mono
    {D D' : ℝ → ℝ} {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hD : ∀ t ∈ Icc u v, HasDerivAt D (D' t) t)
    (hcurv : ∀ t ∈ Ioo u v, 0 < D t → 0 ≤ t^2*D' t+2*t*D t)
    (hpositive : 0 < u^2*D u) :
    u^2*D u ≤ v^2*D v := by
  let F (t : ℝ) := t^2*D t
  have hF (t : ℝ) (ht : t ∈ Icc u v) :
      HasDerivAt F (t^2*D' t+2*t*D t) t := by
    have h := ((hasDerivAt_id t).pow 2).mul (hD t ht)
    convert h using 1
    · rfl
    · simp only [Pi.pow_apply,id_eq,Nat.reduceSub,Nat.cast_ofNat,pow_one,mul_one]
      ring
  apply positive_derivative_region_monotone huv
    (fun t ht => (hF t ht).continuousAt.continuousWithinAt) _ _
    hpositive
  · intro t ht hp
    rw [(hF t ⟨ht.1.le,ht.2.le⟩).deriv]
    exact hcurv t ht (pos_of_mul_pos_right hp (sq_nonneg t))
  · exact fun t ht => (hF t ⟨ht.1.le,ht.2.le⟩).differentiableAt.differentiableWithinAt

end Chord
