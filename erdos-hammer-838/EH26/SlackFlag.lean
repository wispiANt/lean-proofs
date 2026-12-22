module

public import EH26.SlackPlan

/-! A strict supplement estimate in the real model survives the
change of posterior. The apparent division in the missed fraction
cancels against the rounded cell width in the label probability. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}


namespace Approaches
variable {f g : Nat → Rat} {a b : R}

theorem tail (h : Approaches f a) (e : Eventually fun n => f n = g n) :
    Approaches g a := by
  obtain ⟨q,rfl,rfl⟩ := h
  obtain ⟨N,w⟩ := e
  have c : Cauchy g := by
    intro ε p
    obtain ⟨M,u⟩ := q.ok ε p
    exact ⟨N+M,fun i hi j hj => by
      rw [← w i (by omega),← w j (by omega)]
      exact u i (by omega) j (by omega)⟩
  exact ⟨⟨g,c⟩,rfl,Quotient.sound (Seq.same_of_event ⟨N,fun n hn => (w n hn).symm⟩)⟩

theorem cut (h : Approaches f a) (k : Approaches g b) :
    Approaches (fun n => if f n ≤ g n then f n else g n) (if a ≤ b then a else b) := by
  by_cases e : a = b
  · subst b
    rw [if_pos (show a ≤ a by grind)]
    obtain ⟨q,rfl,rfl⟩ := h
    obtain ⟨r,rfl,eq⟩ := k
    let u := fun n => if q n ≤ r n then q n else r n
    have c : Cauchy u := by
      intro ε p
      obtain ⟨N,t⟩ := q.ok ε p
      obtain ⟨M,w⟩ := r.ok ε p
      refine ⟨N+M,fun i hi j hj => ?_⟩
      have := t i (by omega) j (by omega)
      have := w i (by omega) j (by omega)
      unfold u; grind
    refine ⟨⟨u,c⟩,rfl,Quotient.sound (s:=Seq.equiv) ?_⟩
    have z : Seq.Same r q := Quotient.exact eq
    change Seq.Same ⟨u,c⟩ q
    constructor
    · rintro ⟨ε,p,l⟩
      obtain ⟨n,h₁,h₂⟩ := (l.and (Seq.small z.1 p)).some
      change ε ≤ q n - u n at h₁
      unfold u at h₁; grind
    · rintro ⟨ε,p,l⟩
      obtain ⟨n,h₁⟩ := l.some
      change ε ≤ u n - q n at h₁
      unfold u at h₁; grind
  split
  · rename_i w
    exact h.tail ((h.lt k (by grind)).mono fun _ z => by grind)
  · rename_i w
    exact k.tail ((k.lt h (by grind)).mono fun _ z => by grind)

theorem join (h : Approaches f a) (k : Approaches g b) :
    Approaches (fun n => if f n ≤ g n then g n else f n) (if a ≤ b then b else a) := by
  have r := (h.add k).sub (h.cut k)
  rw [show a + b - (if a ≤ b then a else b) = (if a ≤ b then b else a) by grind] at r
  exact r.tail ⟨0,fun n _ => by grind⟩

end Approaches

namespace Layout
variable (A : Layout P t i) (B : Windows P.xs (P.Separated t i))

def missedR (x : Point) : R :=
  let l := A.lo (P.square t i x)
  let h := A.hi (P.square t i x)
  let z := (if h ≤ B.h x then h else B.h x) - (if l ≤ B.l x then B.l x else l)
  (h-l) - (if (0:R) ≤ z then z else 0)

def missed (n : Nat) (x : Point) : Rat :=
  let l := near (A.lo (P.square t i x)) n
  let h := near (A.hi (P.square t i x)) n
  let z := (if h ≤ near (B.h x) n then h else near (B.h x) n) -
    (if l ≤ near (B.l x) n then near (B.l x) n else l)
  (h-l) - (if (0:Rat) ≤ z then z else 0)

theorem missed_limit (x : Point) :
    Approaches (fun n => A.missed B n x) (A.missedR B x) :=
  let l := Approaches.approx (A.lo (P.square t i x))
  let h := Approaches.approx (A.hi (P.square t i x))
  (h.sub l).sub ((Approaches.fixed 0).join
    ((h.cut (Approaches.approx (B.h x))).sub (l.join (Approaches.approx (B.l x)))))

def flagR := sumR P.xs fun x =>
  sumR A.ids (fun j => (A.right j - A.left j) * R.rat (bit (x ∈ A.path j))) * A.missedR B x

def flag (n : Nat) := total P.xs fun x =>
  total A.ids (fun j => A.prob n j * bit (x ∈ A.path j)) * A.missed B n x

theorem flag_limit : Approaches (A.flag B) (A.flagR B) :=
  Approaches.sum (l:=P.xs) (f:=fun n x =>
    total A.ids (fun j => A.prob n j * bit (x ∈ A.path j)) * A.missed B n x)
    (fun x _ => (Approaches.sum (f:=fun n j => A.prob n j * bit (x ∈ A.path j))
      (fun _ _ => ((Approaches.approx _).sub (Approaches.approx _)).mul
        (Approaches.fixed _))).mul (A.missed_limit B x))

variable {A B} {n : Nat} (v : A.Ready B n)

theorem missed_eq {x} (hx : x ∈ P.xs) : (plan v).missed x = A.missed B n x := by
  unfold Dense.missed Dense.common Dense.late Dense.early
  dsimp only
  rw [same v hx]
  let l := near (A.lo (P.square t i x)) n
  let h := near (A.hi (P.square t i x)) n
  let a := near (B.l x) n
  let b := near (B.h x) n
  let z := if l ≤ a then a else l
  let y := if l + (h-l) ≤ a + (b-a) then l + (h-l) else a + (b-a)
  change h-l-(if z ≤ y then y-z else 0) = _
  unfold missed
  dsimp only
  unfold z y l h a b
  grind

theorem flag_eq : (plan v).flag = A.flag B n := by
  rw [Dense.flag_eq]
  apply total_eq
  intro x hx
  dsimp only
  rw [missed_eq v hx,same v hx]
  have p : 0 < A.u n (P.square t i x) := by
    have a := (v.intervals x hx).1
    change near (A.lo (P.square t i x)) n < near (A.hi (P.square t i x)) n at a
    unfold u; grind
  change A.mass n x * (A.missed B n x / A.u n (P.square t i x)) = _
  rw [mass]
  have e := Rat.div_mul_cancel (a:=A.missed B n x) (Rat.ne_of_gt p)
  grind

end Layout
end EH26.Slack
