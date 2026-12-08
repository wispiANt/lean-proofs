module

@[expose] public section

/-!
# The eight-vertex local lemma: computable checkers (core Lean only)

`decide +kernel` evaluates these checkers in the data modules. The local certificate shards import
this module directly; the extension tables reach it via `FracTT4.Local8.Reps`. Neither imports Mathlib.
List folds are defined straight from `List.rec` and branching uses `bif`, so the kernel reduces
them by iota steps without `brecOn` or `Decidable` bookkeeping. Soundness is in `FracTT4.Local8.Basic`.
-/

set_option maxRecDepth 100000

namespace FracTT4.L8

/-! ## Folds -/

noncomputable def lsum {α : Type} (f : α → Nat) (l : List α) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun a _ ih => f a + ih) l

noncomputable def lall {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => f a && ih) l

noncomputable def lany {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a _ ih => f a || ih) l

/-- `f i a` at consecutive indices `i, i+1, …` along the list. -/
noncomputable def allIdx {α : Type} (f : Nat → α → Bool) (l : List α) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun a _ ih i => f i a && ih (i + 1)) l

/-- `l[i]`, default `0`. -/
noncomputable def lget (l : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun a _ ih i => bif i == 0 then a else ih (i - 1)) l

/-! ## Arc oracles -/

/-- Lexicographic index of the pair `i < j` among the 28 pairs of `{0,…,7}`. -/
def pidx (i j : Nat) : Nat := i * (15 - i) / 2 + j - i - 1

/-- Arc oracle of a pair mask: bit `pidx i j` (for `i < j`) records the arc `i → j`. -/
def arcN (t i j : Nat) : Bool :=
  bif Nat.blt i j then t.testBit (pidx i j)
  else bif Nat.blt j i then !(t.testBit (pidx j i)) else false

/-- The tournament `R` on `{0,…,k-1}` plus a vertex `k` with out-neighbourhood mask `m`. -/
def extArc (k R m i j : Nat) : Bool :=
  bif Nat.blt i k && Nat.blt j k then arcN R i j
  else bif i == k && Nat.blt j k then m.testBit j
  else bif j == k && Nat.blt i k then !(m.testBit i)
  else false

/-! ## Dual certificates -/

/-- A weighted TT4 `a → b → c → d` (transitive order) with weight numerator `w`. -/
structure Cov where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  w : Nat

def Cov.zero : Cov := ⟨0, 0, 0, 0, 0⟩

/-- A scaled dual: denominator, seven swap numerators, weighted TT4 rows. -/
structure Cert where
  den : Nat
  s : List Nat
  cv : List Cov

def quadOK (G : Nat → Nat → Bool) (q : Cov) : Bool :=
  Nat.blt q.a 8 && Nat.blt q.b 8 && Nat.blt q.c 8 && Nat.blt q.d 8 &&
  G q.a q.b && G q.a q.c && G q.a q.d && G q.b q.c && G q.b q.d && G q.c q.d

def memQ (i : Nat) (q : Cov) : Bool := i == q.a || i == q.b || i == q.c || i == q.d

/-- TT4 load on the pair `{i, j}`. -/
noncomputable def load (cv : List Cov) (i j : Nat) : Nat :=
  lsum (fun q => bif memQ i q && memQ j q then q.w else 0) cv

noncomputable def stot (s : List Nat) : Nat :=
  lget s 0 + lget s 1 + lget s 2 + lget s 3 + lget s 4 + lget s 5 + lget s 6

/-- The 28 pairs `i < j` of `{0,…,7}`. -/
def pairs : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
   (1, 7), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6),
   (4, 7), (5, 6), (5, 7), (6, 7)]

/-- Scaled dual row for the pair `{i, j}`: a marked link (`j = 7`) has capacity `den` against
`load + ∑_{u ≠ i} s_u`; an inside pair has `load ≤ s_i + s_j`. -/
noncomputable def pairOK (c : Cert) (i j : Nat) : Bool :=
  bif j == 7 then Nat.ble (load c.cv i j + stot c.s) (c.den + lget c.s i)
  else Nat.ble (load c.cv i j) (lget c.s i + lget c.s j)

/-- Scaled dual feasibility for the marked tournament `G` (mark `7`), value `≥ 3/4`. -/
noncomputable def check (G : Nat → Nat → Bool) (c : Cert) : Bool :=
  Nat.blt 0 c.den && Nat.ble (3 * c.den) (4 * lsum Cov.w c.cv) && lall (quadOK G) c.cv &&
  lall (fun p => pairOK c p.1 p.2) pairs

/-- 128 certificates for the marked tournaments `R + 7`, out-neighbourhood `m = 0, 1, …`. -/
noncomputable def rowOK (R : Nat) (cs : List Cert) : Bool :=
  allIdx (fun m c => check (extArc 7 R m) c) cs 0 && Nat.beq (lsum (fun _ => 1) cs) 128

noncomputable def groupsOK (gs : List (Nat × List Cert)) : Bool := lall (fun g => rowOK g.1 g.2) gs

/-! ## One-vertex extension tables -/

/-- Extension entry: the class representative `child` at the next level, a permutation `p`
(of `{0,…,7}`, fixing everything above `k`) and its inverse `q`. -/
structure Ext where
  child : Nat
  p : List Nat
  q : List Nat

def range8 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]

noncomputable def permOK (k : Nat) (p q : List Nat) : Bool :=
  lall (fun i => Nat.blt (lget p i) 8 && Nat.blt (lget q i) 8 && lget q (lget p i) == i &&
    lget p (lget q i) == i && (Nat.ble (k + 1) i || Nat.blt (lget p i) (k + 1)) &&
    (Nat.blt i (k + 1) || lget p i == i)) range8

/-- `child[a][b] = ext[p a][p b]` on `{0,…,k}`, where `ext` is `R` plus vertex `k` with
out-neighbourhood `m`, and `child` is in the next census `RS'`. -/
noncomputable def extOK (RS' : List Nat) (k R m : Nat) (e : Ext) : Bool :=
  lany (fun x => x == e.child) RS' && permOK k e.p e.q &&
  lall (fun a => lall (fun b => arcN e.child a b == extArc k R m (lget e.p a) (lget e.p b))
    (List.range (k + 1))) (List.range (k + 1))

noncomputable def rowsOK (RS' : List Nat) (k : Nat) (rows : List (Nat × List Ext)) : Bool :=
  lall (fun row => Nat.beq (lsum (fun _ => 1) row.2) (2 ^ k) &&
    allIdx (fun m e => extOK RS' k row.1 m e) row.2 0) rows

end FracTT4.L8
