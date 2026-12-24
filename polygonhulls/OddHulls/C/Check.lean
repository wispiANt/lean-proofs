module

public import Mathlib.Data.Nat.Notation

/-! The checker for stars and triangles with whole masses, in natural numbers. Its meaning is proved in `Sound.lean`.
All constants are rounded upwards at the scale `D = 10⁷` (`Bl` and `st` downwards). No search data is needed: the tents
are chosen by the checker. Rows and values are forced to literals. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C.Check

abbrev D : ℕ := 10000000

/-- One step of recursion, so that the kernel passes on a literal. -/
def force {β : Type} (n : ℕ) (f : ℕ → β) : β := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) n
def forceList {α β : Type} (fa : α → (α → β) → β) (l : List α) : (List α → β) → β :=
  List.rec (fun f => f []) (fun x _ ih f => fa x fun y => ih fun t => f (y :: t)) l

def nmax (x y : ℕ) : ℕ := cond (Nat.ble x y) y x
def nmin (x y : ℕ) : ℕ := cond (Nat.ble x y) x y
/-- `p i` for all `i < n`. -/
def upto (n : ℕ) (p : ℕ → Bool) : Bool := Nat.rec true (fun i ih => cond (p i) ih false) n

/-- Constants of a norm with weights `A` (odd) and `B` (even). `S d = |sin (d t)|`, `C y = |cos (y t/2)|`. -/
structure Cst where
  (k A B Bl b0 al kt st ct cu : ℕ)
  (S C : List ℕ)
deriving DecidableEq

/-- `max w_y (a u_y + b v_y)`, the weights alternate. -/
def scan (a b : ℕ) (us : List ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ :=
  List.rec (fun _ _ _ acc => acc) (fun u _ ih vs w w' acc =>
    List.rec acc (fun v vs' _ => force (nmax acc (Nat.mul w (Nat.add (Nat.mul a u) (Nat.mul b v)))) (ih vs' w' w)) vs) us

def rowsGo (c : Cst) (a b : ℕ) (ss : List ℕ) : List ℕ → List ℕ :=
  List.rec (fun _ => []) (fun s _ ih L => (a * b * s * D + scan a b c.C L c.B c.A 0) :: ih L.tail.tail) ss
/-- Cost of two segments `a`, `b` at angle `d t`, for `d < k`, at the scale `D²`. -/
def rows (c : Cst) (a b : ℕ) : List ℕ := rowsGo c a b c.S (c.C ++ c.C)

abbrev Tab := List (List (List ℕ))
def tab (c : Cst) (M : ℕ) : Tab := (List.range (M + 1)).map fun a => (List.range (M + 1 - a)).map fun b => rows c a b
def Tab.row (T : Tab) (a b : ℕ) : List ℕ := (T.getD a []).getD b []

def inner (X r : ℕ) (qs : List ℕ) : List ℕ → Bool :=
  List.rec (fun _ => true) (fun q _ ih L =>
    List.rec true (fun l ls _ => cond (Nat.ble (Nat.add r (Nat.add q l)) X) (ih ls) false) L) qs
def outer (X : ℕ) (Q rs : List ℕ) : List ℕ → Bool :=
  List.rec (fun _ => true) (fun r _ ih L => cond (inner X r Q L) (ih L.tail) false) rs
/-- `P (i+j) + Q j + R i ≤ X` for all lines `i`, `j`. -/
def tri (X : ℕ) (P Q R : List ℕ) : Bool := outer X Q R (P ++ P)
def triAll (T : Tab) (m X : ℕ) : Bool :=
  upto (m + 1) fun a => upto (m + 1 - a) fun b => tri (X * D) (T.row a b) (T.row b (m - a - b)) (T.row (m - a - b) a)

def top (l : List ℕ) : ℕ := List.rec 0 (fun x _ ih => force ih (nmax x)) l
/-- `N` of a group of mass `a` with `f`, at the scale `D`. -/
def tips (T : Tab) (cap : ℕ) : List ℕ := (List.range (cap + 1)).map fun a => top (T.row a 1) / D + 1

def option (c : Cst) (q a G l : ℕ) : ℕ :=
  force (((q * D + c.kt * c.b0 / D + 1) * l) / c.k + 1) fun z =>
  force ((cond (Nat.beq l 1) c.ct (D * D / (l * c.st) + 1)) + 2 * c.kt * l * l / (c.k * c.k) + 1) fun E =>
  force (nmin ((a * D - z) * D / E) (a * l * c.st)) fun x =>
  G + (x * z / D + 1) + (x * x * E / (2 * D * D) + 1) - a * (c.Bl + x)
def best (c : Cst) (q a G : ℕ) (ls : List ℕ) : ℕ :=
  List.rec (G - a * c.Bl) (fun l _ ih => force ih (nmin (option c q a G (l + 1)))) ls
/-- What a group of mass `a` adds to the star. The widths are `l + 1` for `l` in `ls`. -/
def value (c : Cst) (G : List ℕ) (cap q : ℕ) (ls : List ℕ) (a : ℕ) : ℕ :=
  force (cond (Nat.ble a cap) (G.getD a 0) (G.getD cap 0 + (a - cap) * (c.cu + c.B))) fun g => best c q a g ls
def baseN (c : Cst) (q : ℕ) : ℕ := c.B * q + c.al * q ^ 2 + c.b0 * q + (c.kt * c.b0 ^ 2 / (2 * D * D) + 1)

/-- Three hub lines `i`, `j`, `l` with masses `a`, `b`, `1`, and `f` on line 0. -/
def lines (c : Cst) (T : Tab) (a b X : ℕ) : Bool :=
  upto c.k fun i => upto c.k fun j => upto c.k fun l => upto (2 * c.k) fun y =>
    let s := fun d => c.S.getD (d % c.k) 0
    let u := fun d => c.C.getD ((y + 2 * d) % (2 * c.k)) 0
    Nat.ble ((a * b * s (j + c.k - i) + a * s (l + c.k - i) + b * s (l + c.k - j)) * D +
      (cond (Nat.beq (y % 2) 1) c.A c.B) * (a * u i + b * u j + u l) + c.B * D +
      (T.row a 1).getD i 0 + (T.row b 1).getD j 0) (X * D)

/-- `W²/(2√3) + √3 A W` for `W = m`. -/
def triLen (c : Cst) (m X : ℕ) : Bool :=
  Nat.ble (3 * c.A) (m * D) && Nat.ble (2886752 * m ^ 2 + (17320509 * (c.A * m) / D + 1)) X

/-- Everything with `q + 1` edges costs at most `X`. Exact values are used if at most `e - 1` units of the hub lie
outside the two groups. -/
def item (c : Cst) (T : Tab) (cap : ℕ) (ls : List ℕ) (q e X : ℕ) : Bool :=
  forceList force (tips T cap) fun G =>
  forceList force ((List.range (q + 1)).map (value c G cap q ls)) fun V =>
  force (baseN c q) fun B₀ =>
    (upto (q + 1 - e) fun a => upto (q + 1 - e - a) fun b => Nat.ble (Nat.add B₀ (Nat.add (V.getD a 0) (V.getD b 0))) X) &&
    (cond (Nat.beq e 0) (triLen c (q + 1) X) (triAll T (q + 1) X)) &&
    (cond (Nat.beq e 2) (upto q fun a =>
      Nat.ble (Nat.add B₀ (Nat.add (V.getD a 0) (V.getD (q - 1 - a) 0))) X || lines c T a (q - 1 - a) X) (Nat.ble e 1))

/-- Several `q` with one table. -/
def items (c : Cst) (M cap : ℕ) (ls : List ℕ) (qs : List (ℕ × ℕ × ℕ)) : Bool :=
  forceList (forceList (forceList force)) (tab c M) fun T => qs.all fun p => item c T cap ls p.1 p.2.1 p.2.2

end OddHulls.C.Check
