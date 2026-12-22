module

@[expose] public section

/-!
# The least number of subsets in convex position

A question of Erdős and Hammer (1978). Among all sets of n points in the plane
with no three on a line, let F(n) be the least number of subsets in convex
position. Subsets with at most two points count, and so does the empty set.

The main theorem says that log₂ F(n) / (log₂ n)² has a limit c, that a computer
program can approximate c as closely as we like, and that 3/8 ≤ c ≤ 0.45373338733412.

The file uses only the Lean core library. That library has no real numbers, so K
stands for any complete ordered field, which is the textbook description of ℝ.
Any two such fields are isomorphic, and `real_numbers_exist` says there is one.
-/

namespace ErdosHammer
open Lean.Grind
attribute [local instance] Semiring.natCast

/-! ## The real numbers -/

/-- Every nonempty set of elements with an upper bound has a least upper bound. -/
def Complete (K : Type) [LE K] : Prop :=
  ∀ S : K → Prop, (∃ x, S x) → (∃ b, ∀ x, S x → x ≤ b) →
    ∃ s, (∀ x, S x → x ≤ s) ∧ ∀ b, (∀ x, S x → x ≤ b) → s ≤ b

section
variable {K : Type} [Field K] [LE K] [LT K]

/-- The sequence u converges to c. -/
def ConvergesTo (u : Nat → K) (c : K) : Prop :=
  ∀ ε, 0 < ε → ∃ N, ∀ n, N ≤ n → c - ε < u n ∧ u n < c + ε

/-- L n is the binary logarithm of n for every n ≥ 1.
A fraction p/q is at most log₂ n exactly when 2ᵖ ≤ n^q. -/
def IsLog2 (L : Nat → K) : Prop :=
  ∀ n p q : Nat, 0 < n → 0 < q → ((p : K) / (q : K) ≤ L n ↔ 2 ^ p ≤ n ^ q)

/-! ## Points in the plane

A point is a pair of coordinates in K × K. A finite set of points is a list
without repetitions. -/

/-- Twice the signed area of the triangle abc. It is zero exactly when the three
points lie on a line. -/
def area (a b c : K × K) : K :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The points are distinct and no three of them lie on a line. -/
def GeneralPosition (ps : List (K × K)) : Prop :=
  ps.Nodup ∧ ∀ a ∈ ps, ∀ b ∈ ps, ∀ c ∈ ps, a ≠ b → a ≠ c → b ≠ c → area a b c ≠ 0

/-- Every point p of s is a corner of the convex hull of s: some line through p
has all other points of s strictly on one side. -/
def ConvexPosition (s : List (K × K)) : Prop :=
  ∀ p ∈ s, ∃ u v : K, ∀ q ∈ s, q ≠ p → 0 < u * (q.1 - p.1) + v * (q.2 - p.2)

/-- All subsets of a finite set, each listed once. -/
def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => subsets xs ++ (subsets xs).map (x :: ·)

open Classical in
/-- The number of subsets of ps in convex position. -/
noncomputable def convexSubsets (ps : List (K × K)) : Nat :=
  (subsets ps).countP fun s => decide (ConvexPosition s)

variable (K) in
/-- k is the least number of subsets in convex position over all sets of n points
in general position. -/
def IsLeastCount (n k : Nat) : Prop :=
  (∃ ps : List (K × K), GeneralPosition ps ∧ ps.length = n ∧ convexSubsets ps = k) ∧
  ∀ ps : List (K × K), GeneralPosition ps → ps.length = n → k ≤ convexSubsets ps

end

/-! ## Programs

A small functional programming language with binary trees as data. Variables are
numbered from the innermost binding outwards. -/

/-- The programs. -/
inductive Program where
  /-- The variable with number i. -/
  | var (i : Nat)
  /-- A function. In its body, 0 is the argument and 1 is the function itself. -/
  | fn (body : Program)
  /-- Apply the function f to a. -/
  | app (f a : Program)
  /-- The empty tree. -/
  | leaf
  /-- The tree with branches a and b. -/
  | node (a b : Program)
  /-- If t is empty continue with l. Otherwise continue with r, where 0 and 1 are
  the branches of t. -/
  | split (t l r : Program)

/-- The values of programs: trees, and functions with the values of their free
variables. A list of values is stored as a tree. -/
inductive Value where
  | leaf
  | node (a b : Value)
  | closure (env : Value) (body : Program)

/-- Entry i of a list of values. -/
def lookup : Value → Nat → Value
  | .node a _, 0 => a
  | .node _ e, i + 1 => lookup e i
  | _, _ => .leaf

/-- Run a program with its variables given by env. The first argument limits the
depth of the computation, and the result is none if the limit is reached. -/
def run : Nat → Value → Program → Option Value
  | 0, _, _ => none
  | d + 1, env, p => match p with
    | .var i => some (lookup env i)
    | .fn b => some (.closure env b)
    | .app f a => match run d env f, run d env a with
      | some (.closure e b), some v => run d (.node v (.node (.closure e b) e)) b
      | _, _ => none
    | .leaf => some .leaf
    | .node a b => match run d env a, run d env b with
      | some v, some w => some (.node v w)
      | _, _ => none
    | .split t l r => match run d env t with
      | some .leaf => run d env l
      | some (.node a b) => run d (.node a (.node b env)) r
      | _ => none

/-- The natural number n written as a tree with n nodes. -/
def numeral : Nat → Value
  | 0 => .leaf
  | n + 1 => .node (numeral n) .leaf

/-- Program p with input k stops and returns the pair (a, b). -/
def Returns (p : Program) (k a b : Nat) : Prop :=
  ∃ d, run d (.node (numeral k) .leaf) p = some (.node (numeral a) (numeral b))

/-! ## The theorems -/

/-- A complete ordered field exists. -/
theorem real_numbers_exist :
    ∃ (K : Type) (_ : Field K) (_ : LE K) (_ : LT K) (_ : Std.IsLinearOrder K)
      (_ : Std.LawfulOrderLT K) (_ : OrderedRing K), Complete K := by
  sorry

section
variable (K : Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- The least counts and the binary logarithm in the main theorem exist. -/
theorem least_count_and_log_exist (_ : Complete K) :
    (∃ F : Nat → Nat, ∀ n, IsLeastCount K n (F n)) ∧ ∃ L : Nat → K, IsLog2 L := by
  sorry

/-- **Main theorem.** Let F(n) be the least number of subsets in convex position
over all sets of n points in general position. Then log₂ F(n) / (log₂ n)² has a
limit c. One program returns for every k a fraction a/b within 1/2ᵏ of c.
The limit lies between 3/8 and 0.45373338733412. -/
theorem limit_exists_computable_bounds (_ : Complete K) :
    ∃ c : K,
      (∀ (F : Nat → Nat) (L : Nat → K), (∀ n, IsLeastCount K n (F n)) → IsLog2 L →
        ConvergesTo (fun n => L (F n) / L n ^ 2) c) ∧
      (∃ p : Program, ∀ k, ∃ a b : Nat, 0 < b ∧ Returns p k a b ∧
        c - 1 / 2 ^ k < (a : K) / (b : K) ∧ (a : K) / (b : K) < c + 1 / 2 ^ k) ∧
      3 / 8 ≤ c ∧ c ≤ 45373338733412 / 100000000000000 := by
  sorry

end
end ErdosHammer
