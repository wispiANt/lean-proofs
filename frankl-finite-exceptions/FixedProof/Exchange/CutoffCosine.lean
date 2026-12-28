module

public import FixedProof.Exchange.ChainWindow
public import FixedProof.Exchange.CosineTransfer

@[expose] public section

/-! Displacement across the two stopping ranks, coupled by a fixed relabelling. -/

open Finset
open scoped BigOperators Classical
open Last.Sc

namespace Exchange

set_option maxHeartbeats 650000 in
theorem cutoff_cosine {r m N L : ℕ} {K E : ℤ} {h η θ ρ : ℝ} {f : Test m N}
    (geom : Geometry r m N L K E h) (nest : Nested ((r - 1) * L) L f)
    (hθ : 0 < θ) (hρ : 0 < ρ)
    (u : Orders m N) (Z : Orders m N → ℝ) :
    let B := (r - 1) * L
    let T := cutoff B L K E f
    let F := partner r B L K E f
    let v := fun j => valueAt F (K + j) (E - j)
    let Δ := fun w => v (T (u * w)) (u * w) - v (T (u * w)) w
    avg (fun w => min |(T w : ℝ) - v (T w) w| 1) ≤ η →
    EE (fun w => 1 - Real.cos (2 * Real.pi * Z w)) ≤
      28 * η + 14 * EE (fun w => |Δ w - Z w|) + 14 * (ρ + 2) * θ +
      2 / ρ^2 * EE (fun w => Z w^2) +
      32 / θ^2 * (EE (fun w => (maxMoment B L K E 1 F w)^2) +
        2 * √(EE (fun w => (maxMoment B L K E 2 F w)^2))) := by
  intro B T F v Δ dev
  let e := fun w => |(T w : ℝ) - v (T w) w|
  let path := fun w => |v (T (u * w)) w - v (T w) w|
  let q := fun w => |Δ w - Z w|
  let J := fun w => if θ * (1 + |((T (u * w) - T w : ℤ) : ℝ)|) < path w then (1 : ℝ) else 0
  have point (w : Orders m N) :
      1 - Real.cos (2 * Real.pi * Z w) ≤
        14 * (min (e (u * w)) 1 + min (e w) 1 + q w) +
          14 * (ρ + 2) * θ + 2 * (Z w^2 / ρ^2) + 2 * J w := by
    apply cosine_transfer (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hθ.le hρ
    let a := (T (u * w) : ℝ) - v (T (u * w)) (u * w)
    let b := v (T w) w - (T w : ℝ)
    let c := v (T (u * w)) w - v (T w) w
    let d := Δ w - Z w
    have e₁ : (((T (u * w) - T w : ℤ) : ℝ) - Z w) = a + b + c + d := by
      dsimp [a, b, c, d, Δ]
      push_cast
      ring
    rw [e₁]
    have e₂ := abs_add_le a b
    have e₃ := abs_add_le (a + b) c
    have e₄ := abs_add_le (a + b + c) d
    have eb : |b| = e w := abs_sub_comm _ _
    change |a + b + c + d| ≤ |a| + e w + |c| + |d|
    linarith
  have win := cutoff_chain_window geom nest u F hθ
  dsimp only at win
  have eJ : EE J ≤ 16 / θ^2 * (EE (fun w => (maxMoment B L K E 1 F w)^2) +
        2 * √(EE (fun w => (maxMoment B L K E 2 F w)^2))) := by
    refine Eq.trans_le ?_ win
    apply congrArg EE
    funext w
    have h₁ := (cutoff_bounds B L K E f w).2
    have h₂ := (cutoff_bounds B L K E f (u * w)).2
    let l := ((L : ℤ) - T w).toNat
    let l' := ((L : ℤ) - T (u * w)).toNat
    have z : (l : ℤ) = (L : ℤ) - T w := by dsimp [l, T]; omega
    have z' : (l' : ℤ) = (L : ℤ) - T (u * w) := by dsimp [l', T]; omega
    have ed : ((max l l' - min l l' : ℕ) : ℝ) = |((T (u * w) - T w : ℤ) : ℝ)| := by
      rcases le_total l l' with he | he
      · rw [max_eq_right he, min_eq_left he, Nat.cast_sub he]
        have zR : (l : ℝ) = L - (T w : ℝ) := by exact_mod_cast z
        have zR' : (l' : ℝ) = L - (T (u * w) : ℝ) := by exact_mod_cast z'
        have ht : T (u * w) ≤ T w := by omega
        rw [abs_of_nonpos (by exact_mod_cast sub_nonpos.2 ht), zR, zR', Int.cast_sub]
        ring
      · rw [max_eq_left he, min_eq_right he, Nat.cast_sub he]
        have zR : (l : ℝ) = L - (T w : ℝ) := by exact_mod_cast z
        have zR' : (l' : ℝ) = L - (T (u * w) : ℝ) := by exact_mod_cast z'
        have ht : T w ≤ T (u * w) := by omega
        rw [abs_of_nonneg (by exact_mod_cast sub_nonneg.2 ht), zR, zR', Int.cast_sub]
        ring
    change (if θ * (1 + |((T (u * w) - T w : ℤ) : ℝ)|) < path w then (1 : ℝ) else 0) =
      (if θ * (1 + ((max l l' - min l l' : ℕ) : ℝ)) < path w then (1 : ℝ) else 0)
    rw [ed]
  have qdev : EE (fun w => min (e (u * w)) 1) ≤ η := by
    have perm : EE (fun w => min (e (u * w)) 1) = EE (fun w => min (e w) 1) :=
      EΩ_perm (Equiv.mulLeft u) (fun w => min (e w) 1)
    exact perm.trans_le dev
  have dz : EE (fun w => Z w^2 / ρ^2) = (1 / ρ^2) * EE (fun w => Z w^2) := by
    simp only [div_eq_mul_inv, one_mul, ← expect_mul, EE]
    ring
  have le := EE_mono point
  simp only [EE_add, EE_mul, EE_const, dz] at le
  have one : EE (fun w => min (e w) 1) ≤ η := dev
  change EE (fun w => 1 - Real.cos (2 * Real.pi * Z w)) ≤
    28 * η + 14 * EE q + 14 * (ρ + 2) * θ + 2 / ρ^2 * EE (fun w => Z w^2) +
      32 / θ^2 * (EE (fun w => (maxMoment B L K E 1 F w)^2) +
        2 * √(EE (fun w => (maxMoment B L K E 2 F w)^2)))
  simp only [div_eq_mul_inv, one_mul] at *
  linarith [mul_le_mul_of_nonneg_left eJ (by norm_num : (0 : ℝ) ≤ 2)]

end Exchange
