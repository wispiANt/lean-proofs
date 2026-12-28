module

public import Joined.Tree.CompletedMoments
public import Joined.Tree.MergerMomentBudget

@[expose] public section

open Finset

namespace WindowTree

variable {Ω : Type*}

/-- The single repair event bounds both the variance change and the
higher centered moment change of the actual cap. -/
theorem capped_merger_risk (S : Finset Ω) (w : Ω → ℝ)
    (X : Ω → ℕ) (G : Ω → ℝ) (cap : ℕ) (θ m c b M p h left right : ℝ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hM : 0 ≤ M) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hh : 2 ≤ h)
    (hGreedy : (centeredPowerNorm S w 2 G)^2+c*(centeredPowerNorm S w h G)^2 ≤
      (13/10)*(left+right))
    (hcap : ∀ e : ℝ, 1 ≤ e →
      (cappedCenteredPower S w X cap θ e m)^(1/e) ≤
        centeredPowerNorm S w e G + 4*b*M*p^(1/e)) :
    cappedCenteredPower S w X cap θ 2 m +
        c*((cappedCenteredPower S w X cap θ h m)^(1/h))^2 ≤
      (3/2)*(left+right)+120*(1+c)*b^2*M^2*p^(2/h : ℝ) := by
  let V := centeredPowerNorm S w 2 G
  let H := centeredPowerNorm S w h G
  let V' := (cappedCenteredPower S w X cap θ 2 m)^(1/(2 : ℝ))
  let H' := (cappedCenteredPower S w X cap θ h m)^(1/h)
  let E := 4*b*M*p^(1/h : ℝ)
  have hn (e : ℝ) : 0 ≤ cappedCenteredPower S w X cap θ e m := by
    unfold cappedCenteredPower
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2)
      (sum_nonneg fun x hx => mul_nonneg (hw x hx) (Real.rpow_nonneg (abs_nonneg _) _)))
      (mul_nonneg hθ.1
        (sum_nonneg fun x hx => mul_nonneg (hw x hx) (Real.rpow_nonneg (abs_nonneg _) _)))
  have hh₀ : 0 < h := by linarith
  have hpMono : p^(1/(2 : ℝ)) ≤ p^(1/h : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge' hp.1 hp.2 (by positivity)
      (one_div_le_one_div_of_le (by norm_num) hh)
  have hV : V' ≤ V+E := (hcap 2 (by norm_num)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hpMono (show 0 ≤ 4*b*M by positivity)) V)
  have hH : H' ≤ H+E := hcap h (by linarith)
  have hv' : 0 ≤ V' := Real.rpow_nonneg (hn 2) _
  have hh' : 0 ≤ H' := Real.rpow_nonneg (hn h) _
  have hE : 0 ≤ E := mul_nonneg (by positivity : 0 ≤ 4*b*M) (Real.rpow_nonneg hp.1 _)
  have hstep := repaired_merger_quantity V H V' H' c E hv' hh' hc hE hV hH
  have hR := completed_merger_moment_budget left right (V^2+c*H^2) (V'^2+c*H'^2)
    c b M p h (by positivity) (by positivity) hc hp.1 hGreedy hstep
  have he : V'^2 = cappedCenteredPower S w X cap θ 2 m := by
    dsimp [V']
    rw [← Real.rpow_mul_natCast (hn 2),show (1/2 : ℝ)*(2 : ℕ) = 1 by norm_num,Real.rpow_one]
  simpa only [he,H'] using hR

end WindowTree
