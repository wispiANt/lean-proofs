module

public import TokThreshold.Cube
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Power comparison and the secant bound. At fixed average d, decompose
(v,w) along the segment from (d,d) to (0,d/p). -/
open Finset EF
namespace TokThreshold
variable {p a : ℝ} {n : ℕ}

theorem power_step (hp : 0 < p) (hu : p ≤ 1/2) (ha : 0 < a) (ha' : a ≤ 1)
    (he : p^a = 1-p) {v w : ℝ} (hv : 0 ≤ v) (hw : v ≤ w) :
    ((1-p)*v+p*w)^a ≤ p*v^a+(1-p)*w^a := by
  have hq : 0 < 1-p := by linarith
  let d := (1-p)*v+p*w
  have vd : v ≤ d := by unfold d; nlinarith
  have hd := hv.trans vd
  rcases hd.eq_or_lt with h|h
  · change d^a ≤ _
    rw [← h,Real.zero_rpow ha.ne']
    exact add_nonneg (mul_nonneg hp.le (Real.rpow_nonneg hv _))
      (mul_nonneg hq.le (Real.rpow_nonneg (hv.trans hw) _))
  let b := v/d
  have hb : 0 ≤ b := div_nonneg hv h.le
  have hb' : 0 ≤ 1-b := sub_nonneg.mpr ((div_le_one h).mpr vd)
  have hc := Real.concaveOn_rpow ha.le ha'
  have h1 := hc.2 (show d ∈ Set.Ici (0:ℝ) from hd)
    (show (0:ℝ) ∈ Set.Ici 0 by simp) hb hb' (by ring)
  have h2 := hc.2 (show d ∈ Set.Ici (0:ℝ) from hd)
    (show d/p ∈ Set.Ici (0:ℝ) from div_nonneg hd hp.le) hb hb' (by ring)
  have bd : b*d = v := div_mul_cancel₀ _ h.ne'
  have e : b*d+(1-b)*(d/p) = w := by
    rw [bd,← mul_div_assoc,sub_mul,one_mul,bd]
    unfold d
    field_simp
    ring
  simp only [smul_eq_mul,Real.zero_rpow ha.ne',mul_zero,add_zero,bd] at h1
  simp only [smul_eq_mul,e,Real.div_rpow hd hp.le,he] at h2
  change d^a ≤ _
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left h1 hp.le)
    (mul_le_mul_of_nonneg_left h2 hq.le))
  field_simp
  ring

private theorem avg_power (hp : 0 < p) (hu : p ≤ 1/2) (ha : 0 < a) (ha' : a ≤ 1)
    (he : p^a = 1-p) (U : PointSet n) (f : PointSet n → ℝ)
    (mono : Monotone f) (bits : ∀ X, f X = 0 ∨ f X = 1) :
    (avg p U f)^a ≤ avg (1-p) U f := by
  induction U using Finset.induction_on generalizing f with
  | empty =>
    simp only [avg,powerset_empty,sum_singleton,atom,card_empty,Nat.sub_zero,pow_zero,one_mul]
    rcases bits ∅ with h|h <;> simp [h,ha.ne']
  | @insert i U hi ih =>
    have hv : 0 ≤ avg p U f := by
      rw [← avg_const U 0 p]
      apply avg_mono hp.le (by linarith)
      intro X _
      rcases bits X with h|h <;> simp [h]
    have hw : avg p U f ≤ avg p U (fun X => f (insert i X)) :=
      avg_mono hp.le (by linarith) U fun X _ => mono (subset_insert _ _)
    rw [avg_insert p _ _ hi,avg_insert (1-p) _ _ hi,sub_sub_cancel]
    refine (power_step hp hu ha ha' he hv hw).trans (add_le_add
      (mul_le_mul_of_nonneg_left (ih f mono bits) hp.le)
      (mul_le_mul_of_nonneg_left (ih _ ?_ (fun X => bits (insert i X))) (by linarith)))
    exact fun _ _ h => mono (insert_subset_insert i h)

theorem power_comparison (hp : 0 < p) (hu : p ≤ 1/2) (ha : 0 < a) (ha' : a ≤ 1)
    (he : p^a = 1-p) {H : Family n} (inc : Increasing H) :
    (μ p H)^a ≤ μ (1-p) H := by
  rw [← avg_ind,← avg_ind]
  apply avg_power hp hu ha ha' he
  · intro X Y h
    by_cases hx : X ∈ H
    · simp [ind,hx,inc _ hx _ h]
    simp [ind,hx]
    split <;> norm_num
  intro X
  unfold ind
  split <;> simp

theorem secant (ha : 0 < a) (ha' : a ≤ 1) {x l r : ℝ} (hl : 0 ≤ l)
    (h : l ≤ x) (h' : x ≤ r) (c : ℝ) :
    1-x^a+c*x ≤ max (1-l^a+c*l) (1-r^a+c*r) := by
  rcases (h.trans h').eq_or_lt with e|e
  · rw [le_antisymm h (by linarith : x ≤ l)]
    exact le_max_left _ _
  let b := (x-l)/(r-l)
  have hd := sub_pos.mpr e
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr h) hd.le
  have hb' : 0 ≤ 1-b := sub_nonneg.mpr ((div_le_one hd).mpr (by linarith))
  have he : b*r+(1-b)*l = x := by unfold b; field_simp; ring
  have hj := (Real.concaveOn_rpow ha.le ha').2
    (show r ∈ Set.Ici (0:ℝ) from hl.trans e.le)
    (show l ∈ Set.Ici (0:ℝ) from hl) hb hb' (by ring)
  simp only [smul_eq_mul,he] at hj
  let M := max (1-l^a+c*l) (1-r^a+c*r)
  have hr : 1-r^a+c*r ≤ M := le_max_right _ _
  have hl' : 1-l^a+c*l ≤ M := le_max_left _ _
  change _ ≤ M
  linarith only [hj,congrArg (fun z => c*z) he,mul_le_mul_of_nonneg_left hr hb,
    mul_le_mul_of_nonneg_left hl' hb']
end TokThreshold
