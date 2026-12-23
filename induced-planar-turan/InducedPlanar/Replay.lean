module


@[expose] public section

/- A graph is a natural number with a 32-bit adjacency row per vertex.
   The generator supplies cyclic orders, paths and permutations only. -/
namespace Replay

def bit (i : Nat) := 1 <<< i
def row (g i : Nat) := (g >>> (32*i)) &&& 0xffffffff
def get (w i : Nat) := (w >>> (5*i)) &&& 31

-- Replication at stride 31 puts bit i at position 32*i in copy i.
def columnMask := ((bit 640)-1) / ((bit 32)-1)
def deposit (r : Nat) := (r * ((bit 620 - 1) / (bit 31 - 1))) &&& columnMask

def split (base v n x y : Nat) :=
  base ||| ((x ||| bit n) <<< (32*v)) ||| ((y ||| bit v) <<< (32*n)) |||
    (deposit x <<< v) ||| (deposit y <<< n)

def path (n g w : Nat) : Bool :=
  let a := get w 0
  let b := get w 1
  let c := get w 2
  let d := get w 3
  let e := get w 4
  let f := get w 5
  let A := bit a
  let B := bit b
  let C := bit c
  let D := bit d
  let E := bit e
  let F := bit f
  let m := A ||| B ||| C ||| D ||| E ||| F
  m < bit n && m == A+B+C+D+E+F &&
    row g a &&& m == B && row g b &&& m == A+C &&
    row g c &&& m == B+D && row g d &&& m == C+E &&
    row g e &&& m == D+F && row g f &&& m == E

def permute (g p : Nat) : Nat → Nat × Nat × Nat
  | 0 => (0,0,0)
  | i+1 =>
    let (seen,rs,cs) := permute g p i
    let j := get p i
    (seen ||| bit j, rs ||| (row g j <<< (32*i)),
      cs ||| (((g >>> j) &&& columnMask) <<< i))

def iso (n g p target : Nat) : Bool :=
  let (seen,rs,_) := permute g p n
  seen == bit n - 1 && (permute rs p n).2.2 == target

structure Context where
  n : Nat
  count : Nat
  targets : Nat

def consume (ctx : Context) (g w : Nat) : Nat :=
  let n := ctx.n + 1
  if w &&& bit 30 == 0 then
    if path n g w then w >>> 31 else 0
  else
    let idx := w &&& (bit 30 - 1)
    let stride := 32*n
    let target := (ctx.targets >>> (stride*idx)) &&& (bit stride - 1)
    if idx < ctx.count && iso n g (w >>> 31) target then w >>> (31+5*n) else 0

-- x is the first i spokes, y the rest. Try the four possible shared ends.
def cuts (ctx : Context) (base v first d : Nat) (w x y i : Nat) : List Nat → Nat
  | [] => w
  | a::as =>
    let last := bit a
    let l := x + last
    let r := y - last
    let k := i+1
    let step := fun z t => consume ctx (split base v ctx.n l z) t
    let w := if k < 2 then w else
      let w := if 2*k ≤ d then step r w else w
      let w := if 2*k ≤ d+1 then step (r+last) (step (r+first) w) else w
      if 2*k ≤ d+2 then step (r+last+first) w else w
    cuts ctx base v first d w l r k as

def rotations (ctx : Context) (base v neighbors d : Nat) (w : Nat)
    (xs : List Nat) : Nat → Nat
  | 0 => w
  | k+1 => match xs with
    | [] => 0
    | a::as =>
      let t := cuts ctx base v (bit a) d w 0 neighbors 0 xs
      rotations ctx base v neighbors d t (as ++ [a]) k

def rimOK (n g v : Nat) (xs : List Nat) : Bool :=
  let seen := xs.foldl (fun m a => m ||| bit a) 0
  xs.Nodup && seen < bit n && seen &&& bit v == 0 &&
    seen &&& row g v == row g v &&
    (xs.zip (xs.drop 1 ++ xs.take 1)).all fun (a,b) => row g a &&& bit b != 0

def vertices (ctx : Context) (g v w : Nat) : List (List Nat) → Bool
  | [] => v == ctx.n && w == 1
  | rim::rest =>
    let ns := row g v
    let xs := rim.filter fun a => ns &&& bit a != 0
    let base := g - (ns <<< (32*v)) - (deposit ns <<< v)
    rimOK ctx.n g v rim && xs.length ≥ 3 &&
      vertices ctx g (v+1) (rotations ctx base v ns xs.length w xs xs.length) rest

def check (n g : Nat) (rims : List (List Nat)) (w count targets : Nat) :=
  vertices ⟨n,count,targets⟩ g 0 w rims
end Replay
