module

public import EH26.Fill62Table

@[expose] public section
set_option maxHeartbeats 1000000
set_option Elab.async false

/-! Constructive version of Model56.distribute. The continuation consumes
a word and scalar at a leaf. Multiplication composes continuations. -/
namespace EH26.Frame.Table64
open Std Lean.Grind Trajectory Place49 Lead52 Model56
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {A Y : Type} {n : Nat} (s : Schedule A) (join : Y → Y → Y)

def expand : Term → (Words n → Int → Y) → Words n → Int → Y
  | .int a, f, w, z => f w (z*a)
  | .var d i j, f, w, z =>
    if hi : i < n then
      if (d,j) ∈ cells s then
        let r : Fin n := ⟨i,hi⟩
        f (put w r ((d,j)::w r)) z
      else f w 0
    else f w 0
  | .add a b, f, w, z => join (expand a f w z) (expand b f w z)
  | .mul a b, f, w, z => expand a (expand b f) w z

variable {X : Type 1} {F : X → Type} [∀ x, Lean.Grind.Field (F x)] [∀ x, LT (F x)]
  (u : (x : X) → Fin n → Tape (F x)) (typed : ∀ x r, Typed s (u x r))

include typed in
theorem expanded (t : Term) (R : ((x : X) → F x) → Y → Prop)
    (add : ∀ f g p q, R f p → R g q → R (fun x => f x + g x) (join p q))
    (m : Nat) (f : Words n → Int → Y)
    (base : ∀ w : Words n, legal s (m + degree t) w → ∀ z,
      R (fun x => piece (u x) w z (List.finRange n)) (f w z))
    (w : Words n) (hw : legal s m w) (z : Int) :
    R (fun x => piece (u x) w z (List.finRange n) * observe u t x)
      (expand s join t f w z) := by
  induction t generalizing R m f w z with
  | int a =>
    simpa only [expand,scale,observe,Term.eval,ops] using base w hw (z*a)
  | var d i j =>
    have zero : R (fun _ => 0) (f w 0) := by
      have e (x : X) : piece (u x) w 0 (List.finRange n) = 0 := by
        generalize List.finRange n = rs
        induction rs with
        | nil => exact Ring.intCast_zero
        | cons r rs ih =>
          change _ * piece _ _ _ rs = _
          rw [ih,Semiring.mul_zero]
      simpa only [e] using base w (fun r => ⟨(hw r).1,Nat.le_trans (hw r).2
        (Nat.le_add_right _ _)⟩) 0
    rw [expand]
    by_cases hi : i < n
    · rw [dif_pos hi]
      let r : Fin n := ⟨i,hi⟩
      have e (x : X) : observe u (.var d i j) x = u x r d j := by
        simp [observe,Term.eval,Trajectory.read,hi,r]
      by_cases h : (d,j) ∈ cells s
      · rw [if_pos h]
        have ok : legal s (m+1) (put w r ((d,j)::w r)) := by
          intro k
          by_cases eq : r = k
          · subst k
            rw [put_hit]
            exact ⟨List.cons_subset.mpr ⟨h,(hw r).1⟩,Nat.succ_le_succ (hw r).2⟩
          rw [put_miss _ _ _ eq]
          exact ⟨(hw k).1,Nat.le_succ_of_le (hw k).2⟩
        have a := base _ ok z
        simp only [insert _ _ _ _ _ _ rows_distinct (by simp [List.finRange])] at a
        simp only [e]
        exact a
      simp only [if_neg h,e,unused s _ (typed _ r) d j h,Semiring.mul_zero]
      exact zero
    simp [hi,observe,Term.eval,Trajectory.read,Semiring.mul_zero]
    exact zero
  | add a b ia ib =>
    simp only [degree] at base
    have lower (m' : Nat) (h : m' ≤ max (degree a) (degree b)) (q : Words n)
        (ok : legal s (m + m') q) := base q (fun r => ⟨(ok r).1,
          Nat.le_trans (ok r).2 (Nat.add_le_add_left h m)⟩)
    simp only [expand,observe,Term.eval,ops,Semiring.left_distrib]
    exact add _ _ _ _ (ia R add m f (lower _ (Nat.le_max_left _ _)) w hw z)
      (ib R add m f (lower _ (Nat.le_max_right _ _)) w hw z)
  | mul a b ia ib =>
    let S (g : (x : X) → F x) (p : Y) := R (fun x => g x * observe u b x) p
    have plus (g h : (x : X) → F x) (p q) (x : S g p) (y : S h q) : S (fun i => g i + h i) (join p q) := by
      simp only [S,Semiring.right_distrib]
      exact add _ _ _ _ x y
    have k := ia S plus m (expand s join b f) (fun q h t => ib R add (m + degree a) f
      (by rw [Nat.add_assoc]; exact base) q h t) w hw z
    simp only [S,Semiring.mul_assoc] at k
    rw [expand]
    exact k

end EH26.Frame.Table64
