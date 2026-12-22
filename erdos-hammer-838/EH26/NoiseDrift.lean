module

public import EH26.NoiseTransfer

/-! A signed test covariance costs at most three times the ordinary
posterior movement, charged only where the test is in use. -/

@[expose] public section
noncomputable section
namespace EH26.Noise.Run
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe Param
open scoped Classical
variable {X : Type} {k d T : Nat} {F : Frame k d} (R : Run F X T)

def center (u : Nat) (w f : Row → Rat) (x : Row) :=
  w x * (f x - forecast R.xs R.hist f u x)

theorem fixed_prediction (u : Nat) (f : Row → Rat) : R.Past u (forecast R.xs R.hist f u) := by
  intro x hx y hy h
  have e : R.hist u x = R.hist u y := (Laws.code_eq _ _ hx hy).mpr h
  simp only [forecast,posterior,e]

theorem drift (a : List Nat) {i : Nat} (hi : i ∈ R.S.times)
    (w f : Row → Rat) (use : Row → Bool)
    (past : R.Past (i/F.q) w)
    (signs : ∀ x ∈ R.xs, if use x then w x = 0 ∨ w x = 1 ∨ w x = -1 else w x = 0)
    (read : R.Readable (i/F.q) (R.center (i/F.q) w f)) :
    total R.xs (fun x => R.center (i/F.q) w f x * rank R.xs (R.event a i) x) ≤
    3 * total R.xs (fun x => if use x then change R.xs R.hist f (i/F.q) x else 0) := by
  let u := i/F.q
  let h := fun x => w x * R.signal i x
  let p := forecast R.xs R.hist f u
  let q := forecast R.xs R.hist f (u+1)
  have e : total R.xs (fun x => h x * q x) = total R.xs (fun x => h x * f x) := by
    apply conditional_mean
    intro x hx y hy g
    have v : x.1.1.take (u+1) = y.1.1.take (u+1) := (Laws.code_eq _ _ hx hy).mp g
    unfold h
    rw [past x hx y hy (Machine.shrink (z:=x.1) (w:=y.1) (Nat.le_succ u) v),
      R.signal_past i x hx y hy v]
  have v : total R.xs (fun x => R.center u w f x * R.signal i x) =
      total R.xs (fun x => h x * q x - h x * p x) := by
    rw [total_sub,e,← total_sub]
    apply total_eq
    intro x _
    change w x * (f x - p x) * R.signal i x = _
    unfold h
    grind
  rw [R.transfer a hi read,v,← total_mul]
  apply total_le
  intro x hx
  have b : -3 ≤ R.signal i x ∧ R.signal i x ≤ 3 := (R.page _ x).bounded _ _
  have s := signs x hx
  clear e v hi hx signs read
  have upper (r z : Rat) (m : -3 ≤ z ∧ z ≤ 3) (n : 0 ≤ r) :
      z*r ≤ 3*r ∧ -(z*r) ≤ 3*r := by
    have := Rat.mul_le_mul_of_nonneg_right m.1 n
    have := Rat.mul_le_mul_of_nonneg_right m.2 n
    grind
  change h x * q x - h x * p x ≤ 3 * (if use x then distanceOne (p x) (q x) else 0)
  unfold h
  have ms (x y z : Rat) : x*(y-z) = x*y-x*z := by grind
  split at s
  · rename_i t
    rw [if_pos t]
    unfold distanceOne
    split
    · have d := upper (q x - p x) _ b (by grind)
      rw [← ms,Rat.mul_assoc]
      rcases s with s|s|s <;> rw [s]
      · rw [Rat.zero_mul]; grind
      · rw [Rat.one_mul]; exact d.1
      · rw [Rat.neg_mul,Rat.one_mul]; exact d.2
    · have d := upper (p x - q x) _ b (by grind)
      rw [← ms,Rat.mul_assoc,show q x - p x = -(p x - q x) by grind,Rat.mul_neg]
      rcases s with s|s|s <;> rw [s]
      · rw [Rat.zero_mul]; grind
      · rw [Rat.one_mul]; exact d.2
      · rw [Rat.neg_mul,Rat.one_mul,show ∀ z : Rat, - -z = z from fun _ => by grind]; exact d.1
  · rename_i t
    rw [if_neg t,s]; grind

end EH26.Noise.Run
