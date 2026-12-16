module
public import Lean

@[expose] public section
namespace UI4.Gram
def sizeTri (d : Nat) := d*(d+1)/2

def numerator (n a b d : Nat) (klein : Bool) : Int :=
  let r : Int := [a, if a == b then 0 else 1, if b == d then 0 else 1, d].count 0
  let p : Int := [b == 0, a == d, if klein then (a ^^^ d) == b else (a+d)%n == b].count true
  let m : Int := n
  (if r == 4 then m^3 else 0) - m^2*(r*(r-1)/2) + m*p + 2*m*r - 6

-- A linear form in independent symmetric entries, keyed by matrix and indices.
abbrev Form := List (Nat × Int)
abbrev Sym := Nat → Nat → Form
def sym (k : Nat) : Sym := fun i j => [(100*k + 10*min i j + max i j,1)]
def scale (s : Int) (f : Form) : Form := f.map fun (i,x) => (i,s*x)
def diff (x y : Form) := x ++ scale (-1) y
def combine (x y : Sym) (s : Int) : Sym := fun i j => x i j ++ scale s (y i j)

abbrev Table := List (List Int)

-- Unscaled Schur complements avoid division. Dimensions here are at most nine.
def pivots : Nat → Table → Bool
  | 0, _ => true
  | _+1, [] => false
  | _+1, []::_ => false
  | n+1, (p::row)::rest =>
    decide (0 < p) && pivots n (rest.map fun v =>
      List.zipWith (fun x y => p*x - v.headD 0 * y) v.tail row)

def matrix (d : Nat) (raw : List Int) : Table :=
  (List.range d).map fun i => (List.range d).map fun j =>
    let a := min i j
    raw[(sizeTri d - sizeTri (d-a)) + (max i j - a)]?.getD 0

inductive Tree where
  | empty
  | node (x : Int) (l r : Tree)
open Tree

def insert : Nat → Nat → Int → Tree → Tree
  | 0, _, c, empty => node c empty empty
  | 0, _, c, node x l r => node (x+c) l r
  | n+1, i, c, t =>
    let f := fun x l r =>
      if i%2 == 0 then node x (insert n (i/2) c l) r else node x l (insert n (i/2) c r)
    match t with
    | empty => f 0 empty empty
    | node x l r => f x l r

def blank : Tree → Bool
  | empty => true
  | node x l r => x == 0 && blank l && blank r

def checkRows (t : Form) : List (Nat × (Nat → Form)) → List Int → Bool
  | [], raw => raw.isEmpty && t.all (fun x => x.1 < 1024) &&
      blank (t.foldr (fun (i,c) a => insert 10 i c a) empty)
  | (d,f)::fs, raw =>
    let entries := (List.range d).flatMap fun i => scale (raw[i]?.getD 0) (f i)
    decide (d ≤ raw.length) && checkRows (entries ++ t) fs (raw.drop d)

def gram (dim changes : Nat) (m : Sym) (a : Table) : Form :=
  let off := if changes == 0 then 0 else 1
  let ix := List.range (dim-off)
  ix.flatMap fun x => ix.flatMap fun y =>
    let i := x+off
    let j := y+off
    let b := i ≤ changes && off == 1
    let c := j ≤ changes && off == 1
    let f := if b then diff (m i j) (m 0 j) else m i j
    let g := if c then diff f (m i 0) else f
    scale ((a[x]?.getD [])[y]?.getD 0) (if b && c then g ++ m 0 0 else g)

def blocksOK (rows : List (Nat × (Nat → Form))) :
    List (Nat × Nat × Sym) → List Int → Form → Bool
  | [], raw, t => checkRows t rows raw
  | (dim,k,m)::ms, raw, t =>
    let d := dim - if k == 0 then 0 else 1
    let a := matrix d raw
    decide (sizeTri d ≤ raw.length) && pivots d a &&
      blocksOK rows ms (raw.drop (sizeTri d)) (gram dim k m a ++ t)

def verify (data : List Int × Int) (blocks : List (Nat × Nat × Sym))
    (rows : List (Nat × (Nat → Form))) (target : Form) :=
  decide (0 < data.2) && blocksOK rows blocks data.1 (scale (-data.2) target)

def sandwich (n : Nat) (data : List Int × Int) : Bool := Id.run do
  let g := sym 0
  let x := fun b => sym (b+1)
  let blocks := (List.range n).flatMap fun b =>
    [(n+1, if b == 0 then 1 else 0, x b),
     (n+1, if b == 0 then 0 else 1, combine g (x b) (-1))]
  let rows := (List.range n).map fun b => (n+1, fun j => diff (x b 0 j) (g (b+1) j))
  let mut t := scale ((n-1)*(n-2)*(n-3) : Nat) (g 0 0)
  for a in List.range n do
    for b in List.range n do
      for d in List.range n do
        t := scale (-numerator n a b d false) (x b (a+1) (d+1)) ++ t
  return verify data blocks rows t

def derivative (r s : Int) (data : List Int × Int) : Bool := Id.run do
  let g : Sym := fun i j => if (i < 6) ↔ (j < 6) then sym 0 i j else []
  let x := sym 1
  let b := sym 2
  let u := sym 3
  let v := sym 4
  let h := sym 5
  let l := sym 6
  let blocks := [(6,2,combine x b 1),(6,0,combine x b (-1)),(6,0,combine g x (-1)),
    (9,0,combine u v 1),(9,0,combine u v (-1)),(9,2,combine g u (-1)),
    (3,0,combine h l 1),(3,0,combine h l (-1)),
    (3,0,combine (fun i j => g (6+i) (6+j)) h (-1))]
  let rows := [(6,fun j => diff (x 0 j) (g 0 j)),(6,fun j => diff (x 1 j) (g 2 j)),
    (6,fun j => diff (b 0 j) (g 1 j)),(9,fun j => diff (u 0 j) (g 3 j ++ g 6 j)),
    (9,fun j => diff (u 1 j) (g 4 j ++ g 7 j)),(9,fun j => diff (v 0 j) (g 5 j ++ g 8 j))]
  -- D and Z coordinates of w, q and h. Expand both slots bilinearly.
  let coords := fun (i : Nat) => [(([0,2,1][i]?.getD 0), (1:Int),0), (3+i,-1,0),(6+i,1,1)]
  let mut t := scale 144 (g 0 0)
  for (j,c) in [(0,1),(1,1),(2,2)] do
    for (a,p,k) in coords 0 do
      for (d,q,m) in coords j do
        let w := p*q*c
        let f := (if j == 0 then v else u) a d
        t := scale (w*([36,r,s][k+m]?.getD 0)) f ++ t
        if k+m == 0 then t := scale (-36*w) ((if j == 0 then b else x) a d) ++ t
    t := scale (-s*c) ((if j == 0 then l else h) 0 j) ++ t
  return verify data blocks rows t

end UI4.Gram
