module

public import EH26.Table66

/-! Structural validation for generated answer rows. Check the real prior
tests, generated coefficient order, and actual matrix dimensions. Repeated
normalized polynomial keys and repeated observations must agree. -/

@[expose] public section
set_option maxHeartbeats 2000000
set_option Elab.async false
namespace EH26.Frame.Table66
open Trajectory Cert50 Linear Place49 Lead52
open Sweep.Scalar Sweep.Scalar.Field.Uni
open Cert64
variable {A B : Type} [DecidableEq B] (s : Schedule A) (l : Round A B) (a : Answer)
    (p : Step) (T : Tests)

def shape (m n : Nat) (c : Color) : Bool :=
  let k := n * (c.extra + 1)
  c.inverse.length == k && c.forward.length == k &&
    (c.inverse ++ c.forward).all (· < m)

def widthAt (cs : List B) (t : Term) : Nat :=
  let D := selected s l a p T l.new.idxOf (prefixOf l.new)
  let L := finalBasis s l a p T l.new.idxOf (prefixOf l.new)
  (Table64.live D cs L t).length

def row (cs : List B) :=
  readAt a.proposals (cs.map l.new.idxOf) []

def index := proposal a T l.new.idxOf

def fits (cs : List B) (t : Term) : Bool :=
  let ts := termsAt T cs.length
  row l a cs == ts.map (index l a T cs) &&
    index l a T cs t < max 1 (widthAt s l a p T cs t)

/-- This replaces the legacy shape test for an answer. The zero row
uses index zero. Every nonzero index refers to a live coefficient. -/
def checked : Bool :=
  let D := raw s l a p T
  decide l.new.Nodup && p.alphabet == l.new.length &&
    a.colors.length == l.new.length &&
    a.colors.all (shape D.m D.n) &&
    D.polys.map D.target == a.coefficientSigns &&
    (Table64.tests D).all (fun q => fits s l a p T q.1 q.2)

theorem checked_iff :
    checked s l a p T = true ↔
    let D := raw s l a p T
    l.new.Nodup ∧ p.alphabet = l.new.length ∧ a.colors.length = l.new.length ∧
    (∀ c ∈ a.colors, shape D.m D.n c = true) ∧ D.polys.map D.target = a.coefficientSigns ∧
    ∀ q ∈ Table64.tests D, fits s l a p T q.1 q.2 = true := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,and_assoc]

variable (ok : checked s l a p T = true)
include ok

theorem generated : Round62.Generated (pass s l a p T) a.width := by
  rw [pass_eq _ _ _ _ _ ((checked_iff _ _ _ _ _).mp ok).1]
  exact Table65.generated _ _ _ _ _

end EH26.Frame.Table66
