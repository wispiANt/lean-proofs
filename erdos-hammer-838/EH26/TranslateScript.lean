module

public import EH26.TranslateSearch

/-! Effective symbolic computation for a visit. Traverse the actual path
of replies, replacing an illegal path by the first allowed one. This
choice can differ from the one in the semantic compiler. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Translate.Script
open EH26.Trajectory EH26.Sweep EH26.Sweep.Scalar
open EH25.SweepOrder EH25.SweepCodes EH25.Opt
open Trajectory.VisitTree (node paths cells)
variable {u : Family}

abbrev Path (u : Family) (xs : List (Node u)) := EH25.SweepOrder.Reply (Bit u) xs.length
def alphabet (u : Family) := Sweep.finite (width u+1)
def listPaths (xs : List (Node u)) := (paths (alphabet u) xs.length).list
def dim (u : Family) := (width u+1)*6

def nodeEq (u : Family) : (n : Nat) → DecidableEq (node (Bit u) n)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | n+1 =>
    letI := nodeEq u n
    inferInstanceAs (DecidableEq (Unit ⊕ (Bit u × node (Bit u) n)))

def atNode (n : Nat) (z : Nat → Term) : node (Bit u) n → Vec Term (dim u) :=
  letI := nodeEq u n
  fun i j => z ((cells (alphabet u) n (dim u)).list.idxOf (i,j))

def allowed (l : Label u) : (xs : List (Node u)) → Record u → Path u xs → Bool
  | [], _, _ => true
  | x::xs, c, (b,bs) => decide (legal l x c b) && allowed l xs (update l x c b) bs

def normalize (l : Label u) (xs : List (Node u)) (c : Record u) (b : Path u xs) :=
  if allowed l xs c b then b else
    ((listPaths xs).find? (allowed l xs c)).getD b

def advance (l : Label u) : (xs : List (Node u)) → Record u → Path u xs → Record u
  | [], c, _ => c
  | x::xs, c, (b,bs) => advance l xs (update l x c b) bs

def symbolic : (xs : List (Node u)) → Saved u Term →
    (node (Bit u) xs.length → Vec Term (dim u)) → Path u xs → Saved u Term
  | [], s, _, _ => s
  | x::xs, s, z, (b,bs) =>
    symbolic xs (store x s (unpack (z (.inl ())))) (fun i => z (.inr (b,i))) bs

end EH26.Geo.Words.Game.Translate.Script
