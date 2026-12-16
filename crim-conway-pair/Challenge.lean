module

public import Mathlib.Init
public import Std

@[expose] public section

/-!
# CRIM: positions with Conway pair (1,0), with the normal-play classification

I. Bašić, E. Gottlieb and M. Krnc, *CRIM: A Natural Game on Integer Partitions*,
arXiv:2606.16828 (v1, 15 June 2026), Section 5:

> **Question 4.** Characterize positions with Conway pair (1, 0).
>
> **Conjecture 1.** Every P-position is of even rank.

The paper's definitions. A partition `λ = [λ₁, …, λ_r]` has positive parts `λ₁ ≥ ⋯ ≥ λ_r`.
A move removes one row (one part) or one column of the Young diagram (a row move on the
conjugate), the remaining cells closing up into a partition. The empty partition is the only
terminal position. The Sprague-Grundy value `G` is `0` at the terminal position and the mex of
the values of the options elsewhere; the misère Grundy value `G⁻` is defined the same way except
that the terminal position has value `1`. The Conway pair of `λ` is `(G(λ), G⁻(λ))`. A position
is a P-position (losing) under normal play when `G(λ) = 0`. The (Dyson) rank of `λ` is
`|r - λ₁|`.

The formal definitions.

* `Shape`: a list of row lengths, longest first; `Partition p`: every row is positive and no row
  is longer than the one above it. `width p` is the first row's length (`λ₁`), `p.length` is `r`.
* `Move p q`: `q` deletes one row of `p` (`Row`), or deletes the zero-based column `k < width p`
  (`col k p` shortens every row longer than `k` by one and drops rows that become empty).
* `grundy t p`: `t` at the empty shape and the least natural number not among the values of the
  moves elsewhere (`Mex`). `grundy 0` is `G` and `grundy 1` is `G⁻`, so the Conway pair of `p` is
  `(grundy 0 p, grundy 1 p)`.
* `Losing p`: every move from `p` leads to a position that is not losing (well-founded on
  `size`, the number of cells plus the number of rows).
* `dyson p = width p - p.length` (an integer). Its parity is the parity of the paper's rank.
* The boundary word of a partition: `boundary p` lists, from the first row down, one letter `a`
  per row followed by one letter `b` per column ending at that row, so it has `λ₁ + r` letters.
  `rows w` and `cols w` read a word back; `Valid w` says `w` is empty or starts with `a` and ends
  with `b`, and `P w` is `Losing (rows w)`. `F i` is `a` followed by `i` letters `b` (a row of
  length `i`); `G j` is `j` letters `a` followed by `b` (a column of height `j`).
* Languages of words: `cat X Y` is concatenation and `union` is union. `Fo`/`Go` are the words
  `F i`/`G i` with `i` odd, `Fe`/`Ge` with `i` even, `Fp`/`Gp` with `i` even and positive,
  `F3`/`G3` with `i` odd and at least `3`; `letter c` is the one-letter word `c`.
* `C` is the union of three families: `F i` or `G i` with `i` odd (odd rows and columns);
  `F i ++ v ++ G j` with `i`, `j` odd and `v` an odd row or column; and
  `F i ++ F k ++ [a, b] ++ G l ++ G j` with all four indices odd.
  `S` adds eight further families of even length.
* `wordCount X n` is the number of words of length `n` in `X`; `partitionCount X n` is the
  number of valid words `w` of length `n` with `X (rows w)`. By the library lemma `info` (every
  `rows w` is a partition), `encode`, `decode` and `length_boundary` this is the number of
  partitions with `λ₁ + r = n` satisfying `X`.
  `binom` is the binomial coefficient (Pascal's recursion).
* `isLosing p` evaluates the boundary scan: odd length is winning; otherwise peel an end block
  of even length (`F i`, `G j` with `i` or `j` odd), flipping the outcome, until neither end
  block is even (losing) or a single row or column remains (winning).

`question_four` answers Question 4: a partition has Conway pair `(1,0)` exactly when its
boundary word lies in `C`. `even_one` characterizes the normal value one on partitions with
`λ₁ + r` even. `pair_count`, `one_count`, `partition_counts` and `partition_counts_two` count
these partitions by `λ₁ + r = 2m` (`count_two`, `count_question_four` and `count_even_one` are the
word counts). `conjecture1` is Conjecture 1. `isLosing_correct` decides the normal-play outcome of
every partition. `losing_rules` is the underlying classification on valid boundary words: a losing word
has even length, and in an even word removing an end block of even length that leaves a valid
word flips the outcome.
`encode`, `decode` and `length_boundary` relate partitions and boundary words.
-/

namespace Crim
abbrev Shape := List Nat
abbrev Word := List Bool
abbrev a := false
abbrev b := true

def width (p : Shape) := p.headD 0

def Partition : Shape → Prop
  | [] => True
  | n :: p => 0 < n ∧ width p ≤ n ∧ Partition p

inductive Row : Shape → Shape → Prop
  | first (n p) : Row (n :: p) p
  | later (n) {p q} : Row p q → Row (n :: p) (n :: q)

def put (n : Nat) (p : Shape) := if n = 0 then p else n :: p

def col (k : Nat) : Shape → Shape
  | [] => []
  | n :: p => put (if k < n then n-1 else n) (col k p)

def Move (p q : Shape) := Row p q ∨ ∃ k < width p, q = col k p

-- A measure that also works for malformed lists containing zero rows.
def size : Shape → Nat
  | [] => 0
  | n :: p => n + 1 + size p

theorem smaller {p q} (h : Move p q) : size q < size p := by
  have hput (m : Nat) (t : Shape) : size (put m t) ≤ m + 1 + size t := by
    unfold put
    split
    · exact Nat.le_add_left (size t) (m + 1)
    · exact Nat.le_refl _
  rcases h with h | ⟨k,h,rfl⟩
  · induction h with
    | first n p => exact Nat.lt_add_left_iff_pos.mpr (Nat.succ_pos n)
    | later n _ ih => exact Nat.add_lt_add_left ih (n + 1)
  · have hm (n : Nat) : (if k < n then n-1 else n) ≤ n := by
      split
      · exact Nat.sub_le n 1
      · exact Nat.le_refl n
    have le (s : Shape) : size (col k s) ≤ size s := by
      induction s with
      | nil => exact Nat.le_refl _
      | cons n s ih =>
        exact Nat.le_trans (hput _ _) (Nat.add_le_add (Nat.add_le_add_right (hm n) 1) ih)
    cases p with
    | nil => exact absurd h (Nat.not_lt_zero k)
    | cons n s =>
      change k < n at h
      have h1 : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le k) h)
      show size (put (if k < n then n-1 else n) (col k s)) < n + 1 + size s
      rw [if_pos h]
      calc size (put (n-1) (col k s)) ≤ n - 1 + 1 + size (col k s) := hput _ _
        _ = n + size (col k s) := by rw [h1]
        _ ≤ n + size s := Nat.add_le_add_left (le s) n
        _ < n + 1 + size s := Nat.add_lt_add_right (Nat.lt_succ_self n) _

def Losing (p : Shape) : Prop :=
  ∀ q, (h : Move p q) → ¬ Losing q
termination_by size p
decreasing_by exact smaller h

def cols (w : Word) := w.count b
def rows : Word → Shape
  | [] => []
  | false :: w => put (cols w) (rows w)
  | true :: w => rows w

def Live (w : Word) := ∃ t : Word, w = a :: t ++ [b]
def Valid (w : Word) := w = [] ∨ Live w

def P (w) := Losing (rows w)

abbrev B (i : Nat) := List.replicate i b
abbrev A (j : Nat) := List.replicate j a
def F (i) := a :: B i
def G (j) := A j ++ [b]

def strip : Word → Nat × Word × Nat
  | [] => (0,[],0)
  | c :: w =>
    let (i,u,j) := strip w
    if c then (i+1,u,j)
    else if i = 0 ∧ u = [] then (0,[],j+1)
    else (0,a :: (B i ++ u),j)

structure Rules (w : Word) : Prop where
  even : P w → w.length % 2 = 0
  left : ∀ i v, Valid v → w = F i ++ v → w.length % 2 = 0 → i % 2 = 1 → (P w ↔ ¬ P v)
  right : ∀ j v, Valid v → w = v ++ G j → w.length % 2 = 0 → j % 2 = 1 → (P w ↔ ¬ P v)

def boundary : Shape → Word
  | [] => []
  | n :: p => F (n - width p) ++ boundary p

def dyson (p : Shape) : Int := (width p : Int) - p.length

def step (f : Word → Bool) (i : Nat) (u : Word) (j : Nat) : Bool :=
  if u = [] ∧ (i = 0 ∨ j = 0) then false
  else if i % 2 = 1 then !(f (u ++ G j))
  else if j % 2 = 1 then !(f (F i ++ u))
  else true

def scan : Nat → Word → Bool
  | 0, w => w.isEmpty
  | _+1, [] => true
  | n+1, _ :: w =>
    if w.length % 2 = 0 then false
    else
      let (i,u,j) := strip w.dropLast
      step (scan n) i u j

def isLosing (p : Shape) : Bool :=
  let w := boundary p
  scan w.length w

namespace FA
abbrev Lang := Word → Prop
def cat (X Y : Lang) : Lang := fun w => ∃ x y, w = x ++ y ∧ X x ∧ Y y
def union (X Y : Lang) : Lang := fun w => X w ∨ Y w
end FA

def Mex (X : Nat → Prop) (n : Nat) := ¬ X n ∧ ∀ m, m < n → X m

theorem leastGap (X : Nat → Prop) (n : Nat) (h : ¬ X n) : ∃ m, Mex X m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    refine Classical.byCases (p := ∃ i, i < n ∧ ¬ X i) (fun e => ?_) (fun e => ?_)
    · obtain ⟨i,l,p⟩ := e
      exact ih i l p
    exact ⟨n,h,fun i l => Classical.byContradiction fun p => e ⟨i,l,p⟩⟩

theorem rowBound (p : Shape) (f : Shape → Nat) :
    ∃ n, ∀ q, Row p q → f q < n := by
  induction p generalizing f with
  | nil => exact ⟨0,fun _ h => by cases h⟩
  | cons i p ih =>
    obtain ⟨n,h⟩ := ih (fun q => f (i::q))
    refine ⟨n + f p + 1,?_⟩
    intro q r
    cases r with
    | first => exact Nat.lt_succ_of_le (Nat.le_add_left (f p) n)
    | later _ m =>
      exact Nat.lt_of_lt_of_le (h _ m) (Nat.le_trans (Nat.le_add_right n (f p)) (Nat.le_succ _))

theorem colBound (n) (f : Nat → Nat) : ∃ m, ∀ k < n, f k < m := by
  induction n with
  | zero => exact ⟨0,fun k l => absurd l (Nat.not_lt_zero k)⟩
  | succ n ih =>
    obtain ⟨m,h⟩ := ih
    refine ⟨m + f n + 1,?_⟩
    intro k l
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with l' | e
    · exact Nat.lt_of_lt_of_le (h k l') (Nat.le_trans (Nat.le_add_right m (f n)) (Nat.le_succ _))
    · rw [e]
      exact Nat.lt_succ_of_le (Nat.le_add_left (f n) m)

theorem gap (p : Shape) (f : ∀ q, Move p q → Nat) :
    ∃ m, Mex (fun i => ∃ q h, f q h = i) m := by
  classical
  let g := fun q => if h : Move p q then f q h else 0
  obtain ⟨n,r⟩ := rowBound p g
  obtain ⟨m,c⟩ := colBound (width p) (fun k => g (col k p))
  apply leastGap _ (n+m)
  rintro ⟨q,h,e⟩
  have z : g q = n+m := (dif_pos h).trans e
  rcases h with h|⟨k,l,rfl⟩
  · exact Nat.lt_irrefl n
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right n m) (Nat.le_of_eq z.symm)) (r _ h))
  exact Nat.lt_irrefl m
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left m n) (Nat.le_of_eq z.symm)) (c k l))

/-- Both conventions use ordinary mex at every nonempty partition. -/
noncomputable def grundy (t : Nat) (p : Shape) : Nat :=
  if p = [] then t else (gap p (fun q _ => grundy t q)).choose
termination_by size p
decreasing_by all_goals apply smaller; assumption

open FA

def Fs (r : Nat → Prop) : Lang := fun w => ∃ i, r i ∧ w = F i
def Gs (r : Nat → Prop) : Lang := fun w => ∃ i, r i ∧ w = G i
def Fe := Fs (fun i => i % 2 = 0)
def Ge := Gs (fun i => i % 2 = 0)
def Fo := Fs (fun i => i % 2 = 1)
def Go := Gs (fun i => i % 2 = 1)
def Fp := Fs (fun i => i % 2 = 0 ∧ 0 < i)
def Gp := Gs (fun i => i % 2 = 0 ∧ 0 < i)
def F3 := Fs (fun i => i % 2 = 1 ∧ 3 ≤ i)
def G3 := Gs (fun i => i % 2 = 1 ∧ 3 ≤ i)
def letter (c : Bool) : Lang := fun w => w = [c]

local infixl:70 " ⋅ " => cat
local infixl:60 " ∪ₗ " => union

def L := Fo ∪ₗ Go
/-- The three families for Conway pair (1,0). -/
def C := L ∪ₗ Fo ⋅ L ⋅ Go ∪ₗ Fo ⋅ Fo ⋅ letter a ⋅ letter b ⋅ Go ⋅ Go
/-- All even normal ones, including the four extra families and their transposes. -/
def S := C
  ∪ₗ Fe ⋅ Fp ⋅ Go ∪ₗ Fo ⋅ Gp ⋅ Ge
  ∪ₗ Fp ⋅ Gp ⋅ Go ∪ₗ Fo ⋅ Fp ⋅ Gp
  ∪ₗ Fe ⋅ Fo ⋅ Gp ⋅ Go ∪ₗ Fo ⋅ Fp ⋅ Go ⋅ Ge
  ∪ₗ Fe ⋅ Fo ⋅ Fo ⋅ letter b ⋅ G3 ∪ₗ F3 ⋅ letter a ⋅ Go ⋅ Go ⋅ Ge

open Classical in
/-- Count words of exactly n letters, splitting on the first letter. -/
noncomputable def wordCount (X : Lang) : Nat → Nat
  | 0 => if X [] then 1 else 0
  | n+1 => wordCount (fun w => X (a::w)) n + wordCount (fun w => X (b::w)) n

/-- Binomial coefficients by Pascal's recursion. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n k + binom n (k+1)

/-- Count partitions by their unique valid boundary, using encode and decode. -/
noncomputable def partitionCount (X : Shape → Prop) :=
  wordCount (fun w => Valid w ∧ X (rows w))

theorem encode {p} (h : Partition p) :
    Valid (boundary p) ∧ rows (boundary p) = p ∧ cols (boundary p) = width p := by
  sorry

theorem decode {w} (h : Valid w) : boundary (rows w) = w := by
  sorry

theorem length_boundary {p} (h : Partition p) :
    (boundary p).length = width p + p.length := by
  sorry

/-- **Question 4.** A partition has Conway pair `(1,0)` exactly when its boundary word lies
in `C`. -/
theorem question_four {p : Shape} (hp : Partition p) :
    (grundy 0 p = 1 ∧ grundy 1 p = 0) ↔ C (boundary p) := by
  sorry

/-- The normal value one on partitions whose boundary word has even length. -/
theorem even_one {p : Shape} (hp : Partition p) (he : (boundary p).length % 2 = 0) :
    grundy 0 p = 1 ↔ S (boundary p) := by
  sorry

theorem pair_count (m) :
    partitionCount (fun p => grundy 0 p = 1 ∧ grundy 1 p = 0) (2*m) = wordCount C (2*m) := by
  sorry

theorem one_count (m) :
    partitionCount (fun p => grundy 0 p = 1) (2*m) = wordCount S (2*m) := by
  sorry

theorem count_two : wordCount C 2 = 1 ∧ wordCount S 2 = 1 := by
  sorry

theorem count_question_four (m : Nat) (h : 2 ≤ m) :
    wordCount C (2*m) = 2 + binom m 3 := by
  sorry

theorem count_even_one (m : Nat) (h : 2 ≤ m) :
    wordCount S (2*m) = 2 + 3*binom m 3 + 2*binom (m-1) 3 := by
  sorry

/-- Counts by `λ₁ + r = 2m`, `m ≥ 2`: `2 + binom(m,3)` partitions with Conway pair `(1,0)` and
`2 + 3 binom(m,3) + 2 binom(m-1,3)` with normal value one. -/
theorem partition_counts (m) (h : 2 ≤ m) :
    partitionCount (fun p => grundy 0 p = 1 ∧ grundy 1 p = 0) (2*m) =
      2 + binom m 3 ∧
    partitionCount (fun p => grundy 0 p = 1) (2*m) =
      2 + 3*binom m 3 + 2*binom (m-1) 3 := by
  sorry

theorem partition_counts_two :
    partitionCount (fun p => grundy 0 p = 1 ∧ grundy 1 p = 0) 2 = 1 ∧
    partitionCount (fun p => grundy 0 p = 1) 2 = 1 := by
  sorry

/-- **Conjecture 1.** Every losing partition has even (Dyson) rank. -/
theorem conjecture1 {p} (h : Partition p) (loss : Losing p) : 2 ∣ dyson p := by
  sorry

/-- The classification on valid boundary words: losing words have even length, and removing an
even end block from an even word, leaving a valid word, flips the outcome. -/
theorem losing_rules (w : Word) (h : Valid w) : Rules w := by
  sorry

/-- Complete normal-play classification: the boundary scan `isLosing` decides every partition. -/
theorem isLosing_correct {p} (h : Partition p) : isLosing p = true ↔ Losing p := by
  sorry

end Crim
