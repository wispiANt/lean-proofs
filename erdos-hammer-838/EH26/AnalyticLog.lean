module

public import EH26.SlackSupply

/-! A negative logarithm on (0,1] via lower sums of the reciprocal.
Only its two-point tangent inequality will be needed. -/

@[expose] public section
noncomputable section
namespace EH26.Analytic
open Geo.RealPlane Sweep.Scalar.Field.Uni
open Lean.Grind.OrderedRing
open scoped Classical

variable {x y z p q : R}

theorem cancel (p : 0 < z) (h : z*x ≤ z*y) : x ≤ y := by
  change ¬ y < x
  intro b
  exact h (mul_lt_mul_of_pos_left b p)

theorem invEq (h : 0 < x) : x*x⁻¹ = 1 := R.mul_inv (by grind)

theorem reduce (a : 0 < x) (u : R) : x*(u*x⁻¹) = u := by
  have := invEq a; grind

theorem nnProd (a : 0 ≤ x) (b : 0 ≤ y) : 0 ≤ x*y := by
  have := mul_le_mul_of_nonneg_right a b
  grind

theorem sqNN (x : R) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact nnProd h h
  have := nnProd (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
  grind

inductive Score : R → R → Prop
  | start : Score 1 0
  | add {u v a b : R} : Score u a → 0 < v → v ≤ u → u*(b-a) = u-v → Score v b

theorem Score.pos (h : Score x p) : 0 < x := by
  cases h with
  | start => exact R.pos_one
  | add _ t _ _ => exact t

theorem Score.extend (h : Score x p) (a : 0 < y) (b : y ≤ x) :
    Score y (p + (x-y)*x⁻¹) := by
  apply Score.add h a b
  have := invEq h.pos
  grind

theorem Score.truncate (h : Score x p) (a : 0 < z) (b : z ≤ x) (c : x ≤ y) (d : y ≤ 1) :
    ∃ r, Score y r ∧ z*(p-r) ≤ y-x := by
  induction h with
  | start =>
    rw [show y = 1 by grind]
    exact ⟨0,.start,by grind⟩
  | @add u v s w t f g e ih =>
    by_cases l : u ≤ y
    · obtain ⟨r,rh,rk⟩ := ih (by grind) l
      have m : 0 ≤ w-s := cancel t.pos (by grind)
      have := mul_le_mul_of_nonneg_right (show z ≤ u by grind) m
      exact ⟨r,rh,by grind⟩
    · refine ⟨_,t.extend (by grind : 0 < y) (by grind),?_⟩
      have := invEq t.pos
      have eq : u*(w-(s+(u-y)*u⁻¹)) = y-v := by grind
      have m : 0 ≤ w-(s+(u-y)*u⁻¹) := cancel t.pos (by grind)
      have := mul_le_mul_of_nonneg_right (show z ≤ u by grind) m
      grind

def UnitWidth (x : R) := 0 < x ∧ x ≤ 1

theorem Score.atOne {r} (rh : Score 1 r) : r = 0 := by
    generalize ee : (1:R) = u at rh
    induction rh with
    | start => rfl
    | @add u v s w t f g e ih =>
      have high {v s} (h : Score v s) : v ≤ 1 := by
        induction h <;> grind
      have := high t
      have := ih (by grind)
      rw [show u = 1 by grind] at e
      grind

theorem existsLog (a : UnitWidth x) : ∃ r, R.Upper (Score x) r ∧
    ∀ s, R.Upper (Score x) s → r ≤ s := by
  apply R.complete
  · exact ⟨_,.add .start a.1 a.2 (show (1:R)*((1-x)-0) = 1-x by grind)⟩
  refine ⟨(1-x)*x⁻¹, fun p hp => ?_⟩
  obtain ⟨r,rh,rk⟩ := hp.truncate a.1 (show x ≤ x by grind) a.2 (by grind)
  apply cancel a.1
  rw [reduce a.1]
  rw [rh.atOne] at rk
  grind

def L (x : R) := if h : UnitWidth x then (existsLog h).choose else 0

theorem logSpec (a : UnitWidth x) : R.Upper (Score x) (L x) ∧
    ∀ s, R.Upper (Score x) s → L x ≤ s := by
  rw [L,dif_pos a]
  exact (existsLog a).choose_spec

theorem tangent (a : UnitWidth x) (b : UnitWidth y) :
    x-y ≤ x*(L y-L x) := by
  by_cases e : y ≤ x
  · have h : L x ≤ L y - (x-y)*x⁻¹ := by
      apply (logSpec a).2
      intro r rh
      have := (logSpec b).1 _ (rh.extend b.1 e)
      grind
    have := mul_le_mul_of_nonneg_left h (show 0 ≤ x by have := a.1; grind)
    rw [show x*(L y - (x-y)*x⁻¹) = x*L y - (x-y) by have := invEq a.1; grind] at this
    grind
  have h : L x ≤ L y + (y-x)*x⁻¹ := by
    apply (logSpec a).2
    intro r rh
    obtain ⟨s,hs,st⟩ := rh.truncate a.1 (by grind) (by grind) b.2
    have := (logSpec b).1 _ hs
    have l : r-s ≤ (y-x)*x⁻¹ := cancel a.1 (by rw [reduce a.1]; exact st)
    grind
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ x by have := a.1; grind)
  rw [show x*(L y + (y-x)*x⁻¹) = x*L y + (y-x) by have := invEq a.1; grind] at this
  grind

theorem logOne : L 1 = 0 := by
  obtain ⟨hi,lo⟩ := logSpec (show UnitWidth 1 from ⟨R.pos_one,by grind⟩)
  have := hi 0 .start
  have := lo 0 (fun _ h => by rw [h.atOne]; grind)
  grind

theorem low (a : UnitWidth x) : 1-x ≤ L x := by
  have := tangent (show UnitWidth 1 from ⟨R.pos_one,by grind⟩) a
  rw [logOne] at this
  grind

theorem high (a : UnitWidth x) : x*L x ≤ 1-x := by
  have := tangent a (show UnitWidth 1 from ⟨R.pos_one,by grind⟩)
  rw [logOne] at this
  grind

theorem nn (a : UnitWidth x) : 0 ≤ L x := by
  have := low a; have := a.2; grind

end EH26.Analytic
