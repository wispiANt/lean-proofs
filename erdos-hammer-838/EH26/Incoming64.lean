module

public import EH26.Boundary63

/-! Read the incoming prescription in physical order, even on a reverse
pass. The same list of marks supplies the signs on all legal replies. -/

@[expose] public section
namespace EH26.Frame.Incoming64
open Std Lean.Grind Cert50 Syntax60 Pass62 Boundary60
variable {A B M : Type} (C : Cert A B) (n : Nat)

def previous (f : Nat → B) :=
  (List.range n).map (fun i => C.l.prior (f (pos C.l.back n i)))

variable (P : List A → Marks M)
def signs (f : Nat → B) := (P (previous C n f)).map Prod.fst

theorem recover {a : Nat → A} {f : Nat → B} (hf : Replies C (n:=n) a f) :
    previous C n f = (List.range n).map a := by
  apply List.map_congr_left
  intro i hi
  have h := List.mem_range.mp hi
  rw [hf _ (by cases C.l.back <;> simp [pos] <;> omega), inv _ h]

theorem stable {a : Nat → A} (f g : Nat → B) (hf : Replies C (n:=n) a f)
    (hg : Replies C (n:=n) a g) : signs C n P f = signs C n P g := by
  rw [signs,signs,recover C n hf,recover C n hg]

theorem seed_eq (a : Nat → A) :
    previous C n (seed C n a) = (List.range n).map a :=
  recover C n (a:=a) (fun _ _ => C.l.legal _)

variable [IntModule M] [LT M]

/-- In one formal group it suffices to match the ordered values at nonzero signs. -/
theorem seedAgree (a : Nat → A) (vs : List M)
    (values : vs = Cert50.nonzero (P ((List.range n).map a))) :
    Agree (P ((List.range n).map a))
      (Symbols62.mark (signs C n P (seed C n a)) vs) := by
  rw [signs,seed_eq,values]
  exact ⟨(Symbols62.signs ..).symm,by rw [Symbols62.values _ _ (Word53.count_ok _)]⟩

end EH26.Frame.Incoming64
