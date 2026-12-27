module

public import Recht.Check

@[expose] public section

namespace Recht.Four
abbrev Letter := Fin 4
abbrev Word := List Letter
abbrev Poly := List (Word × Int)

/-- The four children prepend letters 0 through 3. Each node stores the
coefficient of the empty suffix, including internal nodes. -/
inductive Tree where
  | tip
  | node (v : Int) (a b c d : Tree)

open Tree
def put : Word → Int → Tree → Tree
  | [], z, tip => node z tip tip tip tip
  | [], z, node v a b c d => node (v+z) a b c d
  | i::w, z, T =>
    let go := fun v a b c d =>
      match i.val with
      | 0 => node v (put w z a) b c d
      | 1 => node v a (put w z b) c d
      | 2 => node v a b (put w z c) d
      | _ => node v a b c (put w z d)
    match T with
    | tip => go 0 tip tip tip tip
    | node v a b c d => go v a b c d

def collect (p : Poly) (T := tip) := p.foldr (fun (w,z) t => put w z t) T

def blank : Tree → Bool
  | tip => true
  | node v a b c d => v == 0 && blank a && blank b && blank c && blank d

def indices := List.finRange 4
def basis (i : Letter) (a : Ix) : Word :=
  let W := [[]] ++ indices.map (fun j => [j]) ++
    indices.flatMap fun j => indices.map fun k => [j,k]
  (W[a.val]?.getD []).map fun j => if j == i then 0 else if j == 0 then i else j

def gram (M : Table) (i : Letter) (p : Poly) : Poly :=
  (List.finRange 21).flatMap fun a =>
    (List.finRange 21).flatMap fun b =>
      p.map fun (w,z) => ((basis i a).reverse ++ w ++ basis i b,entry M a b*z)

def expand : Word → Int → Poly
  | [], z => [([],z)]
  | i::w, z =>
    let p := expand w z
    p ++ p.map fun (v,x) => (i::v,x)

def distinct (z : Int) : Poly :=
  indices.flatMap fun j => indices.flatMap fun k =>
    indices.flatMap fun i => indices.flatMap fun l =>
      if k ≠ j ∧ i ≠ j ∧ i ≠ k ∧ l ≠ j ∧ l ≠ k ∧ l ≠ i then
        expand [i,j,k,l] z else []

/-- Subtract the proposed bound from the two localizer sums. The kernel
checks that every coefficient of this free polynomial is zero. -/
def diff (D e : Int) (G H : Table) : Poly :=
  [([], -24*D)] ++ distinct (e*D) ++
  (indices.flatMap fun i => gram G i [([],1),([i],1)]) ++
  gram H 0 (indices.map fun i => ([i],-1))
