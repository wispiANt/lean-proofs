module
public import UI4.Gram
meta import UI4.Gram

@[expose] public section
open UI4.Gram

open Lean
abbrev Data := Int × Array Int

def readData (α : Type) [FromJson α] (file : String) : IO α := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  IO.ofExcept (fromJson? j)

def requireTrue (p : Bool) (msg : String) : IO Unit := do
  unless p do throw (IO.userError msg)

def entry (raw : Array Int) (start d i j : Nat) : Int :=
  let a := min i j
  raw[start + (sizeTri d - sizeTri (d-a)) + (max i j - a)]!

-- Fraction-free symmetric elimination. Check every division, including
-- off-diagonal updates, and every leading principal minor.
def positive (raw : Array Int) (start d : Nat) : IO Unit := do
  requireTrue (start + sizeTri d ≤ raw.size) "missing coefficients"
  let mut mat := Array.ofFn fun i : Fin (d*d) => entry raw start d (i.val/d) (i.val%d)
  let mut prev : Int := 1
  for k in [:d] do
    let pivot := mat[k*d+k]!
    requireTrue (pivot > 0) s!"nonpositive pivot {k} at {start}"
    for i in [k+1:d] do
      for j in [i:d] do
        let x := pivot*mat[i*d+j]! - mat[k*d+i]!*mat[k*d+j]!
        let q := x / prev
        requireTrue (q*prev == x) "inexact division"
        mat := mat.set! (i*d+j) q
    prev := pivot

namespace Cut
abbrev Word := List Nat
abbrev Poly := List (Int × Word)
abbrev Block := Poly × Poly × Array Poly
abbrev Table := Std.HashMap Word Int

def one : Poly := [(1, [])]
def letter (i k : Nat) : Poly := [(1,[4*i+k])]
def sub (f g : Poly) : Poly := f ++ g.map fun (a,w) => (-a,w)
def X (i : Nat) := letter i 0 ++ letter i 1
def D (i : Nat) := letter i 2 ++ letter i 3
def factors (n : Nat) : List Poly :=
  one :: (List.range n).flatMap fun i =>
    [letter i 0,letter i 1,letter i 2,letter i 3,sub (X i) (D i),sub one (letter i 0)]

def expand (t : Table) (c : Int) (w : Word) : List Poly → Table
  | [] => t.alter w fun x => some (x.getD 0 + c)
  | f::fs => f.foldl (fun a (s,v) => expand a (c*s) (w++v) fs) t

def target (n : Nat) (den : Int) : Table := Id.run do
  let h := letter 0 1
  let k := sub one (letter 0 0)
  let w := sub (X 0) (D 0)
  let d := D 0
  let l : Int := den * (n-1) * (n-2) * (n-3)
  let mut t : Table := {}
  for (a,f) in [(20,[d,X 0,X 0,X 0]),(20,[w,h,h,h]),(78,[d,k]),(-46,[d,k,k]),
      (16,[d,k,k,k]),(60,[w,h]),(55,[w,h,h]),(8,[d,w])] do
    t := expand t (a*l) [] f
  for a in [:n] do
    for b in [:n] do
      for j in [:n] do
        t := expand t (-20*den*numerator n a b j (n == 4)) []
          [sub (letter 0 2) (letter 0 3),X a,X b,X j]
  return t

def rotations (w : Word) := (List.range w.length).map fun j => w.drop j ++ w.take j

def reduce (w : Word) : Word := Id.run do
  let mut v := w
  for _ in [:w.length] do
    let mut found := false
    for r in rotations v do
      if let a::b::tail := r then
        if a/4 == b/4 && ((a%4 == 0 && b%4 == 1) || (a%4 == 1 && b%4 == 0)) then
          v := (4*(a/4)+1)::tail
          found := true
          break
    unless found do break
  return v

-- For each rotation translate the first label to zero, then apply every
-- automorphism fixing zero. GL(2,2) permutes the three nonzero labels freely.
def autos (n : Nat) : List (Array Nat) :=
  if n == 4 then
    [#[0,1,2,3],#[0,1,3,2],#[0,2,1,3],#[0,2,3,1],#[0,3,1,2],#[0,3,2,1]]
  else ((List.range n).filter (fun a => Nat.gcd n a == 1)).map fun a =>
    Array.ofFn fun j : Fin n => a*j.val%n

def key (n : Nat) (perms : List (Array Nat)) (word : Word) : Word := Id.run do
  let w := reduce word
  let mut best := w
  for r in rotations w do
    let i := r.head! / 4
    for p in perms do
      let v := r.map fun x => 4*p[if n == 4 then (x/4 ^^^ i) else (x/4+n-i)%n]! + x%4
      for candidate in [v, v.head! :: v.tail!.reverse] do
        if compare candidate best == .lt then best := candidate
  return best

def check (n : Nat) : IO Unit := do
  let (den,raw) ← readData Data s!"reproduction/four-cutoff-{n}.json"
  let blocks ← readData (Array Block) s!".lake/basis-{n}.json"
  requireTrue (den > 0) "bad denominator"
  let mut t := target n den
  let mut pos := 0
  let mut witnesses := []
  let perms := autos n
  for (m,r,basis) in blocks do
    requireTrue ((factors n).contains m && (factors n).contains r) "unknown factor"
    let d := basis.size
    positive raw pos d
    for f in basis do
      requireTrue (f.all fun (_,w) => w.length ≤ 2 && w.all (· < 4*n)) "invalid polynomial"
    if basis.contains one then
      for (a,b) in [(m,r),(r,m)] do
        if let ([(1,[x])],[(1,[y])]) := (a,b) then
          witnesses := key n perms [x,y] :: witnesses
    for i in [:d] do
      let adj := basis[i]!.map fun (s,w) => (s,w.reverse)
      for j in [i:d] do
        let c := entry raw pos d i j
        if c != 0 then
          t := expand t ((if i == j then -20 else -40)*c) [] [m,adj,r,basis[j]!]
    pos := pos + sizeTri d
  requireTrue (pos == raw.size) "extra data"
  for i in [:n] do
    requireTrue (witnesses.contains (key n perms [4*i+3,4*i+3])) "missing V witness"
    for j in [:n] do
      if i != j then
        for k in [:2] do
          requireTrue (witnesses.contains (key n perms [4*i+2,4*j+k])) "missing U witness"
  let mut res : Table := {}
  for (w,c) in t do
    if c != 0 then res := res.alter (key n perms w) fun x => some (x.getD 0+c)
  for (w,c) in res do
    requireTrue (c == 0) s!"residual {w} = {c}"
  IO.println s!"Cutoff n={n}, {blocks.size} positive blocks, all orbit sums zero"
end Cut

def main : IO Unit := do
  for n in [4:8] do Cut.check n
