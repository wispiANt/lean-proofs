module

public import EH26.SlackAction

/-! Compile paired actions into the existing trajectory and source
machinery. Calibration is needed only at indices strictly below q. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}

variable {X : Type} {C : Nat}
open Laws (atom)

theorem calibrated (M : Machine F X) (s : State F X) (n : Nat)
    (h : ∀ b, Compatible (M.turn b))
    (c : Machine.Calendar F n) (a : Machine.Labels M s n c) :
    (M.source s n c a).Calibrated (M.charge s) := by
  intro i hi x hx j hj
  let q := i/F.q
  let r := i%F.q
  let v := (M.turn (M.atTime s x q)).cell r x.2
  let f (b : State F X) (z : Point) := atom ((M.turn b).aux r z) j
  let g (b : State F X) (z : Point) := if (M.turn b).cell r z = v then f b z else 0
  have p := M.conditioned s n (c.bound i hi) hx g
  have t := M.conditioned s n (c.bound i hi) hx f
  have e : (M.atTime s x q).1.avg (g (M.atTime s x q)) =
      M.charge s i x * (M.atTime s x q).1.avg (f (M.atTime s x q)) :=
    h _ r (Nat.mod_lt _ F.many) x.2 (M.label hx q) j hj
  refine Eq.trans ?_ (p.trans ?_)
  · apply congr_mean
    intro y _
    change (if M.history s n i y = M.history s n i x ∧
      (M.turn (M.atTime s y q)).cell r y.2 = v then f (M.atTime s y q) y.2 else 0) = _
    unfold g
    split <;> split <;> grind
  · rw [e]
    exact (show _ = M.charge s i x * _ from by rw [← Rat.mul_assoc,Rat.mul_comm _ (M.charge s i x),
      Rat.mul_assoc]).trans (congrArg (M.charge s i x * ·) t.symm)

structure Program (F : Frame k d) (X : Type) (C : Nat) where
  action : (s : State F X) → Action s.1 C
  move : State F X → Nat → X

abbrev Memory (F : Frame k d) (X : Type) := X × Option (State F X × Nat)

def beginPair (s : State F X) : State F (Memory F X) := (s.1,s.2,none)

namespace Program
variable (A : Program F X C)

def machine : Machine F (Memory F X) where
  turn s := match s.2.2 with
    | none => (A.action (s.1,s.2.1)).first
    | some (b,j) => carry s.1 ((A.action b).second j)
  move s j := match s.2.2 with
    | none => (A.move (s.1,s.2.1) j,some ((s.1,s.2.1),j))
    | some _ => (s.2.1,none)

theorem ok (s : State F (Memory F X)) : Compatible (A.machine.turn s) := by
  rcases s with ⟨P,u,_|⟨b,j⟩⟩
  · exact (A.action (P,u)).first_ok
  exact compatible (carry_proper P _ ((A.action b).second_ok j))

theorem calibration (s : State F X) (n : Nat) (c : Machine.Calendar F n)
    (a : Machine.Labels A.machine (beginPair s) n c) :
    (A.machine.source (beginPair s) n c a).Calibrated (A.machine.charge (beginPair s)) :=
  calibrated _ _ _ A.ok c a

def half (s : State F X) (j : Nat) : State F (Memory F X) :=
  ((A.action s).first.after j,A.move s j,some (s,j))

theorem next (s : State F X) (j : Nat) : A.machine.turn (A.half s j) = (A.action s).second j :=
  carry_eq _

def step (s : State F X) (j r : Nat) : State F X :=
  (((A.action s).second j).after r,A.move s j)

theorem done (s : State F X) (j r : Nat) :
    A.machine.step (A.half s j) r = beginPair (A.step s j r) := by
  rw [Machine.step,A.next]; rfl

def record (f : ∀ {P : Posterior F}, Action P C → Rat) (s : State F (Memory F X)) :=
  match s.2.2 with
  | none => f (A.action (s.1,s.2.1))
  | some _ => 0

theorem paired (s : State F X) (n : Nat) (f : ∀ {P : Posterior F}, Action P C → Rat) :
    A.machine.meter (beginPair s) (A.record f) (2*n+2) =
      f (A.action s) + (A.action s).first.law.mean (fun j =>
        ((A.action s).second j).law.mean (fun r =>
          A.machine.meter (beginPair (A.step s j r)) (A.record f) (2*n))) := by
  rw [Machine.meter]
  change f (A.action s) + (A.action s).first.law.mean (fun j =>
    A.machine.meter (A.half s j) (A.record f) (2*n+1)) = _
  apply congrArg (f (A.action s) + ·)
  apply congr_mean
  intro j _
  rw [Machine.meter,A.next]
  change 0 + _ = _
  rw [Rat.zero_add]
  apply congr_mean
  intro r _
  rw [A.done]

end Program
end EH26.Slack
