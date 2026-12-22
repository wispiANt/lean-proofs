module

public import EH26.Fixed67Compile
public import EH26.Payload67

/-! Adding ranks to a guard that only reads colors commutes with
scalar elimination. Both lower lists and the runs on arbitrary reports
are consequently unchanged. -/

@[expose] public section
namespace EH26.Frame.Fixed70
open Valued.Indexed
variable {B L : Type}

def lift : Index Unit (List B → Prop) L → Index Unit (List (Nat × B) → Prop) L
  | .literal b => .literal b
  | .guard g is => .guard (fun xs => g (xs.map Prod.snd)) is
  | .atom k is q => .atom k is q
  | .neg p => .neg (lift p)
  | .both p q => .both (lift p) (lift q)
  | .block k p => .block k (lift p)

theorem lift_project (d : Depth) (k : Valued.Kind) (p : Body Unit (List B → Prop)) :
    lift (project () d k p) = project () d k (lift p) := by
  have e : names k (lift p) = names k p := by
    induction p <;> simp_all only [lift,names]
  have rep (s : Name Unit) (l : Nat) :
      lift (replace d k s l p) = replace d k s l (lift p) := by
    clear e
    induction p generalizing l <;> simp_all only [lift,replace]
  unfold project Index.any
  rw [e]
  generalize full () :: names k p = xs
  induction xs with
  | nil => rfl
  | cons s xs ih => simp only [List.foldr_cons,lift,ih]; simp only [choose,lift,rep]

theorem compile (p : Word53.Source B) :
    (Combined55.ranked p).compile () = lift (p.compile ()) := by
  have enc (q : Body Unit (List B → Prop)) : lift (encode q) = encode (lift q) := by
    induction q <;> simp_all only [lift,encode]
  have elim (d : Depth) : lift (p.eliminate () d) = (Combined55.ranked p).eliminate () d := by
    induction p generalizing d <;>
      simp_all only [Source.eliminate,lift,Combined55.ranked,lift_project]
  rw [Source.compile,Source.compile,enc,elim]

theorem lower (p : Word53.Source B) :
    Word53.lower (Combined55.ranked p) = Word53.lower p := by
  rw [Word53.lower,Word53.lower,compile]
  generalize p.compile () = q
  induction q <;> simp_all only [lift,Word53.gather]

theorem run {n : Nat} (c : Fin n → B) (r : Reader Unit (Fin n) L) (ρ : Nat → Fin n)
    (p : Index Unit (List B → Prop) L) :
    (lift p).holds (Rank54.guards c) r ρ ↔ p.holds (fun g is => g (is.map c)) r ρ := by
  induction p generalizing ρ with
  | literal | atom => rfl
  | guard => simp [lift,Index.holds,Rank54.guards,List.map_map,Function.comp_def]
  | neg _ ih => exact not_congr (ih _)
  | both _ _ ih jh => exact and_congr (ih _) (jh _)
  | block _ _ ih => exact exists_congr fun _ => ih _

theorem word (p : Word53.Source B) (r : Cert50.Report B) :
    Rank54.word (Word53.lower p) (Combined55.ranked p) r ↔ Word53.word p r := by
  rw [Rank54.word,Rank54.run,Word53.word,Word53.run,compile]
  exact forall_congr' fun _ => run _ _ _ _

def front {A : Type} (D : Syntax60.Cert A B) : Syntax60.Cert A B :=
  { D with program := Combined55.ranked (Fixed67.plan D).source }

theorem tests {A : Type} (D : Syntax60.Cert A B) :
    (front D).tests = Word53.lower (Fixed67.plan D).source := lower _

end EH26.Frame.Fixed70
