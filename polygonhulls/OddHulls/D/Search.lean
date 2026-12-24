module


/-! A kernel computation over every connected set of `n` cells, `4 ≤ n ≤ 14`.
Meaning and soundness: `Sound.lean`.
* A cell is one number, its **key**: four digits `x + 32` in base 64 (coordinates in the basis `e₀, …, e₃`), plus `2^24`
  for the second type.
* A value `(a + b φ) sin t` is stored as `F a + F' b` with two neighbouring Fibonacci numbers. Its sign is right.
* `Nat.add` etc. are written directly and lists are unfolded by `List.rec`, since the kernel is fastest on these.
The kernel caches every value, so nothing is carried along except keys. -/

@[expose] public section

set_option autoImplicit false
namespace OddHulls.D.Search

/-- Evaluate `x` first, then continue. -/
@[reducible] noncomputable def force {α : Type} (x : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun n _ => f (Nat.succ n)) x
@[reducible] noncomputable def all {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => cond (f a) ih false) l
@[reducible] noncomputable def mem (x : Nat) (l : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a _ ih => cond (Nat.beq x a) true ih) l
@[reducible] noncomputable def allLe (f : Nat → Bool) (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun i ih => cond (f (Nat.succ i)) ih false) n
/-- `l ++ r`, evaluated first. -/
@[reducible] noncomputable def app {α : Type} (l r : List Nat) (k : List Nat → α) : α :=
  List.rec (motive := fun _ => (List Nat → α) → α) (fun k => k r) (fun a _ ih k => ih (fun r => k (a :: r))) l k

noncomputable def x0 (k : Nat) : Nat := Nat.mod k 64
noncomputable def x1 (k : Nat) : Nat := Nat.mod (Nat.div k 64) 64
noncomputable def x2 (k : Nat) : Nat := Nat.mod (Nat.div k 4096) 64
noncomputable def x3 (k : Nat) : Nat := Nat.mod (Nat.div k 262144) 64
noncomputable def y0 (k : Nat) : Nat := Nat.sub 64 (x0 k)
noncomputable def y1 (k : Nat) : Nat := Nat.sub 64 (x1 k)
noncomputable def y2 (k : Nat) : Nat := Nat.sub 64 (x2 k)
noncomputable def y3 (k : Nat) : Nat := Nat.sub 64 (x3 k)

/-- `F a + F' b`. -/
noncomputable def L (a b : Nat) : Nat := Nat.add (Nat.mul 102334155 a) (Nat.mul 165580141 b)
/-- `det (e_a, k)` plus a constant, `a = 0, …, 4`. -/
noncomputable def g0 (k : Nat) : Nat := L (x1 k) (Nat.add (x2 k) (x3 k))
noncomputable def g1 (k : Nat) : Nat := L (Nat.add (x2 k) (y0 k)) (x3 k)
noncomputable def g2 (k : Nat) : Nat := L (Nat.add (x3 k) (y1 k)) (y0 k)
noncomputable def g3 (k : Nat) : Nat := L (y2 k) (Nat.add (y0 k) (y1 k))
noncomputable def g4 (k : Nat) : Nat := L (Nat.add (y0 k) (y3 k)) (Nat.add (y1 k) (y2 k))
/-- A constant minus `g0 + g1 + g2 + g3`. -/
noncomputable def g5 (k : Nat) : Nat :=
  L (Nat.add (x0 k) (y3 k)) (Nat.add (Nat.mul 2 (Nat.add (x0 k) (y3 k))) (Nat.add (x1 k) (y2 k)))

/-- `det (b - a, p)` plus a constant that does not depend on `p`. -/
noncomputable def tw (a b p : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.mul (Nat.add (x0 b) (y0 a)) (g0 p)) (Nat.mul (Nat.add (x1 b) (y1 a)) (g1 p)))
    (Nat.add (Nat.mul (Nat.add (x2 b) (y2 a)) (g2 p)) (Nat.mul (Nat.add (x3 b) (y3 a)) (g3 p)))) (Nat.mul 64 (g5 p))
/-- `p` is to the left of the line from `a` to `b`, or on it. -/
noncomputable def left (a b p : Nat) : Bool := Nat.ble (tw a b a) (tw a b p)
/-- Twice the area of a positively oriented triangle. -/
noncomputable def tri (a b p : Nat) : Nat := Nat.sub (tw a b p) (tw a b a)

/-! ### The hull -/

/-- `K` is to the left of the sides `a b, …, z q` of a polygon, and the triangles from `q` are positively oriented. -/
noncomputable def sides (K : List Nat) (q : Nat) (H : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun a => all (left a q) K)
    (fun b _ ih a => cond (Nat.ble 1 (tri q a b)) (cond (all (left a b) K) (ih b) false) false) H
noncomputable def len (H : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) H
/-- `K` lies in the polygon with corners `q, a, H`, at least three and at most 42. -/
noncomputable def hull (K : List Nat) (q : Nat) (H : List Nat) (a : Nat) : Bool :=
  force (len H) fun n => cond (Nat.ble 1 n) (cond (Nat.ble n 40) (cond (all (left q a) K) (sides K q H a) false) false) false
/-- Twice the area of the fan. -/
noncomputable def fan (q : Nat) (H : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun b _ ih a => Nat.add (tri q a b) (ih b)) H

/-! Insertion of a corner. This is only a hint: all that is proved is that the result consists of old corners and `p`. -/

/-- `p` is to the right of some side of the polygon. -/
noncomputable def out (p q : Nat) (H : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun a => Bool.not (left a q p)) (fun b _ ih a => cond (left a b p) (ih b) true) H
noncomputable def last (H : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun a => a) (fun b _ ih _ => ih b) H
/-- The side `a b` is seen from `p`. -/
noncomputable def sees (p a b : Nat) : Bool := Nat.ble (tw a b p) (tw a b a)
/-- `v` tells whether the side before `a` is seen. -/
noncomputable def build (p q : Nat) (H : List Nat) : Nat → Bool → List Nat :=
  List.rec (motive := fun _ => Nat → Bool → List Nat) (fun a v => cond (sees p a q) (cond v [] [a, p]) [a])
    (fun b _ ih a v => cond (sees p a b) (cond v (ih b true) (a :: p :: ih b true)) (a :: ih b false)) H
noncomputable def insert (p : Nat) (H : List Nat) : List Nat :=
  match H with
  | [] => []
  | q :: H => cond (out p q H q) (build p q H q (sees p (last H q) q)) (q :: H)

/-! ### The bound -/

noncomputable def top (g : Nat → Nat) (K : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun a _ ih => cond (Nat.ble ih (g a)) (g a) ih) K
noncomputable def bot (g : Nat → Nat) (K : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 1000000000000 (fun a _ ih => cond (Nat.ble (g a) ih) (g a) ih) K
noncomputable def width (g : Nat → Nat) (K : List Nat) : Nat := Nat.sub (top g K) (bot g K)

/-- `Σ x_a w_a` plus the pairs is at most `R` for all `x` with sum `j`. -/
noncomputable def steps (j R w0 w1 w2 w3 w4 : Nat) : Bool :=
  allLe (fun a =>
    force (Nat.mul a w0) fun s => force (Nat.add w1 (Nat.mul 102334155 a)) fun w1 =>
    force (Nat.add w2 (Nat.mul 165580141 a)) fun w2 => force (Nat.add w3 (Nat.mul 165580141 a)) fun w3 =>
    force (Nat.add w4 (Nat.mul 102334155 a)) fun w4 => force (Nat.sub j a) fun j =>
    allLe (fun b =>
      force (Nat.add s (Nat.mul b w1)) fun s => force (Nat.add w2 (Nat.mul 102334155 b)) fun w2 =>
      force (Nat.add w3 (Nat.mul 165580141 b)) fun w3 => force (Nat.add w4 (Nat.mul 165580141 b)) fun w4 =>
      force (Nat.sub j b) fun j =>
      allLe (fun c =>
        force (Nat.add s (Nat.mul c w2)) fun s => force (Nat.add w3 (Nat.mul 102334155 c)) fun w3 =>
        force (Nat.add w4 (Nat.mul 165580141 c)) fun w4 => force (Nat.sub j c) fun j =>
        allLe (fun d => Nat.ble (Nat.add (Nat.add s (Nat.mul d w3))
          (Nat.mul (Nat.sub j d) (Nat.add w4 (Nat.mul 102334155 d)))) R) j) j) j) j

/-- Every completion of `K` by `j` more cells has its hull below `T`. -/
noncomputable def ok (T j : Nat) (K H : List Nat) : Bool :=
  match H with
  | q :: a :: H =>
    cond (hull K q H a) (
      force (width g0 K) fun w0 => force (width g1 K) fun w1 => force (width g2 K) fun w2 =>
      force (width g3 K) fun w3 => force (width g4 K) fun w4 =>
      force (Nat.add (Nat.mul 1000000000 (Nat.add (Nat.add (fan q H a) 390881700) (Nat.mul 409336620 j)))
        (Nat.mul 763932023 (Nat.add (Nat.add w0 w1) (Nat.add (Nat.add w2 w3) w4)))) fun s =>
      cond (Nat.ble s (Nat.mul 1000000000 T))
        (force (Nat.div (Nat.sub (Nat.mul 1000000000 T) s) 1000000000) fun R => steps j R w0 w1 w2 w3 w4) false) false
  | _ => false

/-! ### Neighbours and the search -/

/-- The five neighbours of a cell, in cyclic order. -/
noncomputable def nbr (k : Nat) (f : Nat → Nat → Nat → Nat → Nat → List Nat) : List Nat :=
  cond (Nat.ble 16777216 k)
    (f (Nat.sub k 16777152) (Nat.sub k 16515072) (Nat.sub k 16777217) (Nat.sub k 16781312) (Nat.sub k 17035327))
    (f (Nat.add k 16777217) (Nat.add k 16781312) (Nat.add k 17035327) (Nat.add k 16777152) (Nat.add k 16515072))

/-- The neighbours of `k` that are not in `seen`. If `thin`, no cell of the animal has two neighbours next to each other
in the cyclic order, and those excluded by this rule are left out. -/
noncomputable def fresh (thin : Bool) (K seen : List Nat) (k : Nat) : List Nat :=
  nbr k fun a b c d e =>
    let skip (p x r : Nat) : Bool := cond (mem x seen) true (cond thin (cond (mem p K) true (mem r K)) false)
    let use (p x r : Nat) (l : List Nat) : List Nat := cond (skip p x r) l (x :: l)
    force a fun a => force b fun b => force c fun c => force d fun d => force e fun e =>
      use e a b (use a b c (use b c d (use c d e (use d e a []))))

/-- The corners of a cell, in positive order. -/
noncomputable def corners (k : Nat) (f : Nat → Nat → Nat → Nat → Nat → List Nat) : List Nat :=
  cond (Nat.ble 16777216 k)
    (f (Nat.sub k 17035264) (Nat.sub k 16519104) (Nat.sub k 16773184) (Nat.sub k 16781249) (Nat.sub k 16777279))
    (f (Nat.add k 4033) (Nat.add k 63) (Nat.add k 258048) (Nat.sub k 258112) (Nat.sub k 4032))

noncomputable def allCorners (K : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun k _ ih => corners k fun a b c d e =>
    force a fun a => force b fun b => force c fun c => force d fun d => force e fun e => a :: b :: c :: d :: e :: ih) K

/-- Hint only: the hull of the points `S`, starting from the polygon `H`. -/
noncomputable def insertAll (S H : List Nat) (k : List Nat → Bool) : Bool :=
  List.rec (motive := fun _ => List Nat → Bool) k (fun p _ ih H => app (insert p H) [] ih) S H

/-- The hull of the cells `K` themselves is at most `T`. -/
noncomputable def full (T : Nat) (K : List Nat) : Bool :=
  match K with
  | [] => false
  | k :: _ => app (allCorners K) [] fun S => app (allCorners [k]) [] fun H => insertAll S H fun H =>
    match H with
    | q :: a :: H => cond (hull S q H a) (Nat.ble (fan q H a) T) false
    | _ => false

/-- **The search.** `K`: chosen cells, `H`: their polygon, `todo`: cells next to `K` that are still open, `seen`: all cells
considered so far. True if each animal with `j` cells more than `K` that extends `K` by cells reachable through `todo`
has a hull of at most `T`. -/
noncomputable def visit (thin : Bool) (T : Nat) : Nat → List Nat → List Nat → List Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => List Nat → List Nat → List Nat → List Nat → Bool) (fun K _ _ _ => full T K)
    fun j ih K H todo seen =>
      List.rec (motive := fun _ => Bool) true (fun a rest next =>
        cond (app (insert a H) [] fun H => cond (ok T j (a :: K) H) true
          (app (fresh thin (a :: K) seen a) [] fun new => app rest new fun todo => app new seen fun seen =>
            ih (a :: K) H todo seen)) next false) todo

/-- The doubled hull of the path polygon with `n` cells, in units of `sin t`: `a + b φ`. -/
def T : Nat → Nat × Nat
  | 4 => (10, 5) | 5 => (18, 4) | 6 => (25, 5) | 7 => (25, 10) | 8 => (35, 10) | 9 => (41, 13)
  | 10 => (43, 19) | 11 => (48, 24) | 12 => (53, 29) | 13 => (64, 32) | 14 => (68, 39) | _ => (0, 0)

/-- Cells `O`, `O + e₀`, `O + e₂` and their neighbours. -/
def near : List Nat := [8521760, 25298977, 25303072]
def nearTodo : List Nat := [25557087, 25298912, 25036832, 8521825, 8783905, 8517665, 8263650, 8525920, 8788000, 8525855, 8267745]
/-- Cells `O`, `O + e₀`, `O + e₄` and their neighbours, without those next to a neighbour in the cyclic order. -/
def far : List Nat := [8521760, 25298977, 25557087]
def farTodo : List Nat := [8521825, 8263650, 9042015, 8779870]

/-- All sets of `n` cells that contain the three cells of `near`, or thin ones with those of `far`, stay below `T n`. -/
noncomputable def run (thin : Bool) (n : Nat) : Bool :=
  force (L (T n).1 (T n).2) fun T => app (cond thin farTodo nearTodo) [] fun todo => app (cond thin far near) [] fun K =>
    app todo K fun seen => visit thin T (Nat.sub n 3) K K todo seen

end OddHulls.D.Search
