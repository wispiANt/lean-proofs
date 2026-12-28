module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowTree

variable {Ω : Type*}

/-- The finite weighted Lᵖ seminorm. -/
noncomputable def weightedPowerNorm (S : Finset Ω) (w : Ω → ℝ) (p : ℝ)
    (f : Ω → ℝ) : ℝ :=
  (∑ x ∈ S, w x*|f x|^p)^(1/p)

/-- The finite weighted Lᵖ norm about the mean. -/
noncomputable def centeredPowerNorm (S : Finset Ω) (w : Ω → ℝ) (p : ℝ)
    (f : Ω → ℝ) : ℝ :=
  weightedPowerNorm S w p (fun x => f x - ∑ y ∈ S, w y*f y)

private theorem weighted_minkowski (S : Finset Ω) (w f g : Ω → ℝ) (p : ℝ)
    (hp : 1 ≤ p) (hw : ∀ x ∈ S, 0 ≤ w x) :
    weightedPowerNorm S w p (fun x => f x+g x) ≤
      weightedPowerNorm S w p f + weightedPowerNorm S w p g := by
  let H x := (w x)^(1/p : ℝ)
  have hP : 0 < p := by linarith
  have hscale (z : Ω → ℝ) (x : Ω) (hx : x ∈ S) :
      |H x*z x|^p = w x*|z x|^p := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hw x hx) _),
      Real.mul_rpow (Real.rpow_nonneg (hw x hx) _) (abs_nonneg _)]
    rw [← Real.rpow_mul (hw x hx), one_div_mul_cancel hP.ne', Real.rpow_one]
  have h := Real.Lp_add_le S (fun x => H x*f x) (fun x => H x*g x) hp
  simp_rw [← mul_add] at h
  unfold weightedPowerNorm
  rwa [sum_congr rfl (fun x hx => hscale (fun x => f x+g x) x hx),
    sum_congr rfl (fun x hx => hscale f x hx),
    sum_congr rfl (fun x hx => hscale g x hx)] at h

private theorem weighted_constant_norm (S : Finset Ω) (w : Ω → ℝ) (p c : ℝ)
    (hp : 0 < p) (hnorm : ∑ x ∈ S, w x = 1) :
    weightedPowerNorm S w p (fun _ => c) = |c| := by
  unfold weightedPowerNorm
  rw [← sum_mul,hnorm,one_mul,← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Change the center of a finite normalized power norm. -/
theorem weighted_power_recenter (S : Finset Ω) (w f : Ω → ℝ) (h : ℝ) (μ ν : ℝ)
    (hh : 1 ≤ h) (hw : ∀ x ∈ S, 0 ≤ w x) (hn : ∑ x ∈ S, w x = 1) :
    weightedPowerNorm S w h (fun x => f x-ν) ≤ weightedPowerNorm S w h (fun x => f x-μ)+|μ-ν| := by
  have he : (fun x => f x-μ+(μ-ν)) = (fun x => f x-ν) := by funext x; ring
  have hb := weighted_minkowski S w (fun x => f x-μ) (fun _ => μ-ν) h hh hw
  rw [he,weighted_constant_norm S w h (μ-ν) (by linarith) hn] at hb
  exact hb

/-- Move a greedy cutoff only on a failing pool. Its centered Lᵖ norm
increases by at most twice the clip width times the p-th root of the
failure probability. This handles the exceptional-moment term in
§25.2 before taking the convex-order cap. -/
theorem exceptional_repair_moment (S : Finset Ω) (w X Y : Ω → ℝ)
    (E : Ω → Prop) [DecidablePred E] (p B : ℝ)
    (hp : 1 ≤ p) (hB : 0 ≤ B) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hnorm : ∑ x ∈ S, w x = 1)
    (hzero : ∀ x ∈ S, ¬E x → Y x = X x)
    (hbound : ∀ x ∈ S, |Y x-X x| ≤ B) :
    centeredPowerNorm S w p Y ≤ centeredPowerNorm S w p X +
      2*B*(∑ x ∈ S.filter E, w x)^(1/p) := by
  let D x := Y x-X x
  let P := ∑ x ∈ S.filter E, w x
  let m := ∑ x ∈ S, w x*D x
  have hp' : 0 < p := by linarith
  have hP₀ : 0 ≤ P := sum_nonneg fun x hx => hw x (mem_filter.mp hx).1
  have hP₁ : P ≤ 1 := by
    rw [← hnorm]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x hx _ => hw x hx)
  have hP : P ≤ P^(1/p : ℝ) := calc
    _ = P^(1 : ℝ) := (Real.rpow_one P).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' hP₀ hP₁ (by positivity)
      (by rw [div_le_iff₀ hp',one_mul]; exact hp)
  have hD : weightedPowerNorm S w p D ≤ B*P^(1/p) := by
    unfold weightedPowerNorm
    have hsum : (∑ x ∈ S, w x*|D x|^p) ≤ B^p*P := by
      dsimp [P]
      rw [mul_sum,sum_filter]
      refine sum_le_sum fun x hx => ?_
      by_cases he : E x
      · rw [ite_eq_left he,mul_comm _ (w x)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hbound x hx) hp'.le) (hw x hx)
      · simp [D,hzero x hx he,Real.zero_rpow hp'.ne',he]
    refine (Real.rpow_le_rpow (sum_nonneg fun x hx => mul_nonneg (hw x hx) (Real.rpow_nonneg (abs_nonneg _) _))
      hsum (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hB _) hP₀, ← Real.rpow_mul hB, mul_one_div_cancel hp'.ne', Real.rpow_one]
  have hm : |m| ≤ B*P^(1/p) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hP hB)
    dsimp [P]
    rw [mul_sum,sum_filter]
    refine sum_le_sum fun x hx => ?_
    rw [abs_mul, abs_of_nonneg (hw x hx)]
    by_cases he : E x
    · rw [ite_eq_left he,mul_comm]
      exact mul_le_mul_of_nonneg_right (hbound x hx) (hw x hx)
    · simp [D,hzero x hx he,he]
  have hym : (∑ x ∈ S, w x*Y x) = (∑ x ∈ S, w x*X x)+m := by
    dsimp [m,D]
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  unfold centeredPowerNorm
  rw [hym, show (fun x => Y x-((∑ y ∈ S, w y*X y)+m)) =
    (fun x => (X x-∑ y ∈ S, w y*X y)+(D x-m)) by funext x; dsimp [D]; ring]
  refine (weighted_minkowski _ _ _ _ _ hp hw).trans ?_
  have hh := weighted_minkowski S w D (fun _ => -m) p hp hw
  rw [weighted_constant_norm S w p (-m) hp' hnorm, abs_neg] at hh
  have hb := hh.trans (add_le_add hD hm)
  rw [show 2*B*P^(1/p : ℝ) = B*P^(1/p : ℝ) + B*P^(1/p : ℝ) by ring]
  exact add_le_add le_rfl (by simpa only [sub_eq_add_neg] using hb)


/-- Centered absolute powers meet the discrete convexity hypothesis
used by the adjacent-integer cap comparison. -/
theorem centered_power_discrete_convex (m p : ℝ) (hp : 1 ≤ p) :
    Monotone (fun i : ℕ => |((i+1 : ℕ) : ℝ)-m|^p - |(i : ℝ)-m|^p) := by
  apply monotone_nat_of_le_succ
  intro i
  let u := (i : ℝ)-m
  let v := ((i+2 : ℕ) : ℝ)-m
  let z := ((i+1 : ℕ) : ℝ)-m
  have hmid : z = (1/2 : ℝ)*u + (1/2 : ℝ)*v := by dsimp [z,u,v]; push_cast; ring
  have habs : |z| ≤ (1/2 : ℝ)*|u| + (1/2 : ℝ)*|v| := by
    rw [hmid]
    have h := abs_add_le ((1/2 : ℝ)*u) ((1/2 : ℝ)*v)
    simpa only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)] using h
  have hpow := Real.rpow_le_rpow (abs_nonneg _) habs (zero_le_one.trans hp)
  have hj := (convexOn_rpow hp).2 (show |u| ∈ Set.Ici 0 from abs_nonneg u)
    (show |v| ∈ Set.Ici 0 from abs_nonneg v) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ)+1/2 = 1)
  simp only [smul_eq_mul] at hj
  change |z|^p-|u|^p ≤ |v|^p-|z|^p
  linarith only [hpow.trans hj]

/-- Combine the two component perturbations in the merger quantity
Var+c‖·−E·‖ₚ². A common Lᵖ bound for the failure error also bounds
the L² term when p≥2. -/
theorem repaired_merger_quantity (V H V' H' c E : ℝ)
    (hV' : 0 ≤ V') (hH' : 0 ≤ H')
    (hc : 0 ≤ c) (hE : 0 ≤ E) (hvar : V' ≤ V+E) (hmoment : H' ≤ H+E) :
    Real.sqrt (V'^2+c*H'^2) ≤ Real.sqrt (V^2+c*H^2)+Real.sqrt (1+c)*E := by
  have hfirst : V'^2+c*H'^2 ≤ (V+E)^2+c*(H+E)^2 :=
    add_le_add (pow_le_pow_left₀ hV' hvar 2)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH' hmoment 2) hc)
  have hcross : V+c*H ≤ Real.sqrt (V^2+c*H^2)*Real.sqrt (1+c) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    nlinarith only [mul_nonneg hc (sq_nonneg (V-H))]
  refine (Real.sqrt_le_sqrt hfirst).trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  rw [Real.sq_sqrt (by positivity)]
  conv_rhs => rw [add_sq, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hcross hE]

end WindowTree
