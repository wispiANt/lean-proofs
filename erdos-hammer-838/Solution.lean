module

public import EH838Round88

/-! The definitions below are copied from Challenge.lean. The proof first
transports the statement along an ordered field isomorphism, then applies
the result for the field of rational Cauchy sequences modulo null sequences. -/

@[expose] public section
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

/-! ## Any two complete ordered fields are isomorphic

First the rationals inside a complete ordered field and their density. -/

attribute [local instance] Ring.intCast

section Rationals
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

theorem nat_lt {a b : Nat} : (a : K) < b ↔ a < b := by
  refine ⟨OrderedRing.lt_of_natCast_lt_natCast a b, fun h => ?_⟩
  have := OrderedRing.natCast_le_natCast_of_le (R := K) _ _ (show a + 1 ≤ b from h)
  rw [Semiring.natCast_succ] at this
  have := OrderedRing.zero_lt_one (R := K)
  grind

theorem nat_pos {b : Nat} (h : 0 < b) : (0 : K) < b := by
  have := nat_lt (K := K).mpr h
  rwa [Semiring.natCast_zero] at this

theorem int_lt {a b : Int} (h : a < b) : (a : K) < b := by
  have p := nat_pos (K := K) (show 0 < (b - a).toNat by omega)
  have e : (((b - a).toNat : Nat) : K) = ((b - a : Int) : K) := by
    rw [← Ring.intCast_natCast, Int.toNat_of_nonneg (by omega)]
  rw [e, Ring.intCast_sub] at p
  grind

/-- The rational q as an element of K. -/
noncomputable def cast (q : Rat) : K := (q.num : K) / (q.den : K)

theorem div_eq {a b c : K} (hb : b ≠ 0) (h : a = c * b) : a / b = c := by
  have := Field.div_mul_cancel (x := a) hb
  have z : (a / b - c) * b = 0 := by grind
  rcases Field.of_mul_eq_zero z with z | z <;> grind

theorem cast_eq {q : Rat} {n : Int} {d : Nat} (hd : 0 < d) (h : q * (d : Rat) = (n : Rat)) :
    cast (K := K) q = (n : K) / (d : K) := by
  have qd := nat_pos (K := K) q.den_pos
  have dd := nat_pos (K := K) hd
  have z : q.num * (d : Int) = n * (q.den : Int) := by
    have a : q * (q.den : Rat) = (q.num : Rat) := by
      have w : q = (q.num : Rat) / ((q.den : Int) : Rat) := by
        rw [← Rat.divInt_eq_div]; exact q.num_divInt_den.symm
      have p : ((q.den : Int) : Rat) ≠ 0 := by
        have := q.den_pos
        exact fun e => by have := Rat.intCast_inj.mp (e.trans (by rfl : (0 : Rat) = ((0 : Int) : Rat))); omega
      have := Rat.div_mul_cancel (a := (q.num : Rat)) p
      rw [← w] at this
      exact this
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul, Rat.intCast_mul, ← a, ← h, Rat.intCast_natCast, Rat.intCast_natCast]
    grind
  have k : (q.num : K) * (d : K) = (n : K) * (q.den : K) := by
    have := congrArg (fun z : Int => (z : K)) z
    simpa only [Ring.intCast_mul, Ring.intCast_natCast] using this
  have b := Field.div_mul_cancel (x := (n : K)) (y := (d : K)) (by grind)
  refine div_eq (by grind) ?_
  have c : ((q.num : K) - (n : K) / (d : K) * (q.den : K)) * (d : K) = 0 := by grind
  rcases Field.of_mul_eq_zero c with c | c <;> grind

theorem rat_den (q : Rat) : q * (q.den : Rat) = (q.num : Rat) := by
  have w : q = (q.num : Rat) / ((q.den : Int) : Rat) := by
    rw [← Rat.divInt_eq_div]; exact q.num_divInt_den.symm
  have p : ((q.den : Int) : Rat) ≠ 0 := by
    have := q.den_pos
    exact fun e => by have := Rat.intCast_inj.mp (e.trans (by rfl : (0 : Rat) = ((0 : Int) : Rat))); omega
  have := Rat.div_mul_cancel (a := (q.num : Rat)) p
  rw [← w] at this
  exact this

theorem cast_den (q : Rat) : cast (K := K) q * (q.den : K) = (q.num : K) :=
  Field.div_mul_cancel (by have := nat_pos (K := K) q.den_pos; grind)

theorem cast_add (p q : Rat) : cast (K := K) (p + q) = cast p + cast q := by
  have u := nat_pos (K := K) p.den_pos
  have v := nat_pos (K := K) q.den_pos
  rw [cast_eq (n := p.num * q.den + q.num * p.den) (Nat.mul_pos p.den_pos q.den_pos)
    (by
      have := rat_den p; have := rat_den q
      rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, Rat.natCast_mul,
        Rat.intCast_natCast, Rat.intCast_natCast]
      grind)]
  rw [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_mul, Semiring.natCast_mul,
    Ring.intCast_natCast, Ring.intCast_natCast, ← cast_den p, ← cast_den q]
  have := OrderedRing.mul_pos u v
  exact div_eq (by grind) (by grind)

theorem cast_mul (p q : Rat) : cast (K := K) (p * q) = cast p * cast q := by
  have u := nat_pos (K := K) p.den_pos
  have v := nat_pos (K := K) q.den_pos
  rw [cast_eq (n := p.num * q.num) (Nat.mul_pos p.den_pos q.den_pos)
    (by
      have := rat_den p; have := rat_den q
      rw [Rat.intCast_mul, Rat.natCast_mul]
      grind)]
  rw [Ring.intCast_mul, Semiring.natCast_mul, ← cast_den p, ← cast_den q]
  have := OrderedRing.mul_pos u v
  exact div_eq (by grind) (by grind)

theorem cast_nat (n : Nat) : cast (K := K) (n : Rat) = n := by
  rw [cast_eq (n := n) (d := 1) (by decide) (by rw [Rat.intCast_natCast]; exact Rat.mul_one _),
    Ring.intCast_natCast, Semiring.natCast_one]
  grind

theorem cast_zero : cast (K := K) 0 = 0 := by
  have := cast_nat (K := K) 0
  rwa [Semiring.natCast_zero (α := K)] at this
theorem cast_one : cast (K := K) 1 = 1 := by
  have := cast_nat (K := K) 1
  rwa [Semiring.natCast_one (α := K)] at this
theorem cast_neg (q : Rat) : cast (K := K) (-q) = -cast q := by
  have := cast_add (K := K) (-q) q
  rw [show -q + q = 0 by grind, cast_zero] at this
  grind

theorem cast_pos {q : Rat} (h : 0 < q) : (0 : K) < cast q := by
  have d := nat_pos (K := K) q.den_pos
  have n : (0 : K) < (q.num : K) := by
    have := int_lt (K := K) (show 0 < q.num by simpa using (Rat.lt_iff 0 q).mp h)
    rwa [Ring.intCast_zero] at this
  rw [← cast_den q] at n
  apply Classical.byContradiction
  intro k
  have := OrderedRing.mul_le_mul_of_nonneg_right (show cast (K := K) q ≤ 0 by grind)
    (show (0 : K) ≤ q.den by grind)
  grind

theorem cast_lt {p q : Rat} : cast (K := K) p < cast q ↔ p < q := by
  have mono {p q : Rat} (h : p < q) : cast (K := K) p < cast q := by
    have := cast_pos (K := K) (show 0 < q + -p by grind)
    rw [cast_add, cast_neg] at this
    grind
  refine ⟨fun h => Classical.byContradiction fun k => ?_, mono⟩
  by_cases e : p = q
  · rw [e] at h; grind
  · have := mono (show q < p by grind); grind

theorem cast_le {p q : Rat} : cast (K := K) p ≤ cast q ↔ p ≤ q := by
  have := cast_lt (K := K) (p := q) (q := p)
  grind

theorem cast_div (a : Nat) {b : Nat} (hb : 0 < b) :
    cast (K := K) ((a : Rat) / (b : Rat)) = (a : K) / (b : K) := by
  rw [cast_eq (n := a) hb ?_, Ring.intCast_natCast]
  rw [Rat.intCast_natCast]
  exact Rat.div_mul_cancel (by have := Rat.natCast_pos.mpr hb; grind)

/-- Every element is below some natural number. -/
theorem below_nat (complete : Complete K) (x : K) : ∃ n : Nat, x < n := by
  apply Classical.byContradiction
  intro no
  obtain ⟨s, up, least⟩ := complete (fun y => ∃ n : Nat, y = n) ⟨_, 0, rfl⟩
    ⟨x, by rintro _ ⟨n, rfl⟩; have := fun h => no ⟨n, h⟩; grind⟩
  have := OrderedRing.zero_lt_one (R := K)
  have := least (s - 1) (by
    rintro _ ⟨n, rfl⟩
    have := up _ ⟨n + 1, rfl⟩
    rw [Semiring.natCast_succ] at this
    grind)
  grind

/-- A rational number lies strictly between any two different elements. -/
theorem dense (complete : Complete K) {x y : K} (h : x < y) :
    ∃ q : Rat, x < cast q ∧ cast q < y := by
  have one := OrderedRing.zero_lt_one (R := K)
  obtain ⟨m, hm⟩ := below_nat complete (1 / (y - x))
  obtain ⟨i, hi⟩ := below_nat complete (-x)
  have dpos : 0 < y - x := by grind
  have inv := Field.div_mul_cancel (x := (1 : K)) (y := y - x) (by grind)
  have mpos : (0 : K) < m := by
    apply Classical.byContradiction; intro k
    have := OrderedRing.mul_le_mul_of_nonneg_right (show 1 / (y - x) ≤ 0 by grind)
      (show 0 ≤ y - x by grind)
    grind
  have wide := OrderedRing.mul_lt_mul_of_pos_right hm dpos
  have m0 : 0 < m := by
    have := (nat_lt (K := K) (a := 0) (b := m)).mp (by rwa [Semiring.natCast_zero])
    exact this
  -- the first j with x < j/m - i
  have stop : ∃ j : Nat, (x + i) * m < j := below_nat complete _
  have first : ∃ j : Nat, (x + i) * m < j ∧ ∀ k : Nat, k < j → ¬ (x + i) * m < k := by
    obtain ⟨j, hj⟩ := stop
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases c : ∃ k : Nat, k < j ∧ (x + i) * m < k
      · obtain ⟨k, a, b⟩ := c; exact ih k a b
      · exact ⟨j, hj, fun k a b => c ⟨k, a, b⟩⟩
  obtain ⟨j, hj, low⟩ := first
  have jpos : 0 < j := by
    apply Classical.byContradiction; intro k
    have e : j = 0 := by omega
    rw [e, Semiring.natCast_zero] at hj
    have := OrderedRing.mul_pos (show 0 < x + i by grind) mpos
    grind
  have hi' := low (j - 1) (by omega)
  have e : (j : K) = ((j - 1 : Nat) : K) + 1 := by
    rw [← Semiring.natCast_succ, Nat.sub_add_cancel jpos]
  refine ⟨(j : Rat) / (m : Rat) + -(i : Rat), ?_⟩
  rw [cast_add, cast_neg, cast_nat, cast_div _ m0]
  have w := Field.div_mul_cancel (x := (j : K)) (y := (m : K)) (by grind)
  constructor
  · apply Classical.byContradiction; intro k
    have := OrderedRing.mul_le_mul_of_nonneg_right
      (show (j : K) / m ≤ x + i by grind) (show (0 : K) ≤ m by grind)
    grind
  · apply Classical.byContradiction; intro k
    have := OrderedRing.mul_le_mul_of_nonneg_right
      (show y + i ≤ (j : K) / m by grind) (show (0 : K) ≤ m by grind)
    grind

theorem lt_iff_cast (complete : Complete K) {x y : K} :
    (∀ q : Rat, cast q < x → cast q < y) → x ≤ y := by
  intro h
  apply Classical.byContradiction; intro k
  obtain ⟨q, a, b⟩ := dense complete (show y < x by grind)
  have := h q b
  grind

theorem cut_add (complete : Complete K) (x y : K) (p : Rat) :
    cast p < x + y ↔ ∃ q : Rat, cast q < x ∧ cast (p + -q) < y := by
  constructor
  · intro h
    obtain ⟨q, a, b⟩ := dense complete (show cast p - y < x by grind)
    exact ⟨q, b, by rw [cast_add, cast_neg]; grind⟩
  · rintro ⟨q, a, b⟩
    rw [cast_add, cast_neg] at b
    grind

theorem cut_mul (complete : Complete K) {x : K} (hx : 0 < x) (y : K) (p : Rat) :
    cast p < x * y ↔ ∃ q : Rat, cast q < y ∧ cast p < x * cast q := by
  constructor
  · intro h
    have e := Field.div_mul_cancel (x := cast (K := K) p) (y := x) (by grind)
    have l : cast p / x < y := by
      apply Classical.byContradiction; intro k
      have := OrderedRing.mul_le_mul_of_nonneg_right (show y ≤ cast p / x by grind)
        (show 0 ≤ x by grind)
      grind
    obtain ⟨q, a, b⟩ := dense complete l
    have := OrderedRing.mul_lt_mul_of_pos_right a hx
    exact ⟨q, b, by grind⟩
  · rintro ⟨q, a, b⟩
    have := OrderedRing.mul_lt_mul_of_pos_left a hx
    grind

end Rationals
/-- An isomorphism of ordered fields. -/
structure Iso (K M : Type) [Field K] [LT K] [Field M] [LT M] where
  f : K → M
  lt : ∀ {x y}, f x < f y ↔ x < y
  add : ∀ x y, f (x + y) = f x + f y
  mul : ∀ x y, f (x * y) = f x * f y
  surj : ∀ y, ∃ x, f x = y

section Isomorphism
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {M : Type} [Field M] [LE M] [LT M] [Std.IsLinearOrder M]
  [Std.LawfulOrderLT M] [OrderedRing M]

/-- y has the same rational numbers below it as x. -/
def SameCut (x : K) (y : M) : Prop := ∀ q : Rat, cast q < x ↔ cast q < y

theorem eq_of_cut (h : Complete K) {x y : K} (c : SameCut x y) : x = y := by
  have := lt_iff_cast h (fun q => (c q).mp)
  have := lt_iff_cast h (fun q => (c q).mpr)
  grind

theorem exists_image (h : Complete K) (k : Complete M) (x : K) : ∃ y : M, SameCut x y := by
  have one := OrderedRing.zero_lt_one (R := K)
  obtain ⟨u, _, hu⟩ := dense h (show x - 1 < x by grind)
  obtain ⟨v, hv, _⟩ := dense h (show x < x + 1 by grind)
  obtain ⟨y, up, least⟩ := k (fun y => ∃ q : Rat, cast q < x ∧ y = cast q) ⟨_, u, hu, rfl⟩
    ⟨cast v, by
      rintro _ ⟨q, hq, rfl⟩
      have := cast_lt (K := K).mp (show cast q < cast v by grind)
      exact cast_le.mpr (by grind)⟩
  refine ⟨y, fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · obtain ⟨r, a, b⟩ := dense h hq
    have := up _ ⟨r, b, rfl⟩
    have := cast_lt (K := M).mpr (cast_lt.mp a)
    grind
  · apply Classical.byContradiction; intro no
    have := least (cast q) (by
      rintro _ ⟨r, hr, rfl⟩
      have := cast_lt (K := K).mp (show cast r < cast q by grind)
      exact cast_le.mpr (by grind))
    grind

theorem below_scaled_pos (x : K) (p : Rat) {q : Rat} (hq : 0 < q) :
    cast p < x * cast q ↔ cast (p / q) < x := by
  have e : cast (K := K) p = cast (p / q) * cast q := by
    rw [← cast_mul, Rat.div_mul_cancel (by grind)]
  have c := cast_pos (K := K) hq
  rw [e]
  constructor
  · intro h
    apply Classical.byContradiction; intro k
    have := OrderedRing.mul_le_mul_of_nonneg_right (show x ≤ cast (p / q) by grind)
      (show 0 ≤ cast q by grind)
    grind
  · exact fun h => OrderedRing.mul_lt_mul_of_pos_right h c

theorem below_scaled_neg (x : K) (p : Rat) {q : Rat} (hq : q < 0) :
    cast p < x * cast q ↔ x < cast (p / q) := by
  have e : cast (K := K) p = cast (p / q) * cast q := by
    rw [← cast_mul, Rat.div_mul_cancel (by grind)]
  have c := cast_lt (K := K).mpr hq
  rw [cast_zero] at c
  rw [e]
  constructor
  · intro h
    apply Classical.byContradiction; intro k
    have := OrderedRing.mul_le_mul_of_nonneg_right (show cast (p / q) ≤ x by grind)
      (show 0 ≤ -cast q by grind)
    grind
  · intro h
    have := OrderedRing.mul_lt_mul_of_pos_right h (show 0 < -cast q by grind)
    grind

/-- **Any two complete ordered fields are isomorphic.** -/
theorem exists_iso (h : Complete K) (k : Complete M) : Nonempty (Iso K M) := by
  let f : K → M := fun x => (exists_image h k x).choose
  have cut (x : K) : SameCut x (f x) := (exists_image h k x).choose_spec
  have up {x y : K} (l : x < y) : f x < f y := by
    obtain ⟨q, a, b⟩ := dense h l
    have := (cut y q).mp b
    have := mt (cut x q).mpr (by grind)
    grind
  have lt {x y : K} : f x < f y ↔ x < y := by
    refine ⟨fun l => Classical.byContradiction fun no => ?_, up⟩
    by_cases e : x = y
    · rw [e] at l; grind
    · have := up (show y < x by grind); grind
  have fc (q : Rat) : f (cast q) = cast q := by
    refine (eq_of_cut k fun p => ?_)
    rw [← cut, cast_lt, cast_lt]
  have add (x y : K) : f (x + y) = f x + f y := by
    refine (eq_of_cut k fun p => ?_)
    rw [← cut, cut_add h, cut_add k]
    exact exists_congr fun q => and_congr (cut x q) (cut y _)
  have zero : f 0 = 0 := by have := fc 0; rwa [cast_zero, cast_zero] at this
  have neg (x : K) : f (-x) = -f x := by
    have := add (-x) x
    rw [show -x + x = 0 by grind, zero] at this
    grind
  have scaled (x : K) (p q : Rat) : cast p < x * cast q ↔ cast p < f x * cast q := by
    rcases (show q < 0 ∨ q = 0 ∨ 0 < q by grind) with hq | rfl | hq
    · rw [below_scaled_neg x p hq, below_scaled_neg (f x) p hq, ← fc, lt]
    · rw [cast_zero, cast_zero, Semiring.mul_zero, Semiring.mul_zero]
      have a := cast_lt (K := K) (p := p) (q := 0)
      have b := cast_lt (K := M) (p := p) (q := 0)
      rw [cast_zero] at a b
      rw [a, b]
    · rw [below_scaled_pos x p hq, below_scaled_pos (f x) p hq, cut]
  have pos {x : K} (hx : 0 < x) (y : K) : f (x * y) = f x * f y := by
    have fx : 0 < f x := by have := up hx; rwa [zero] at this
    refine (eq_of_cut k fun p => ?_)
    rw [← cut, cut_mul h hx, cut_mul k fx]
    exact exists_congr fun q => and_congr (cut y q) (scaled x p q)
  have mul (x y : K) : f (x * y) = f x * f y := by
    rcases (show x < 0 ∨ x = 0 ∨ 0 < x by grind) with hx | rfl | hx
    · have := pos (show 0 < -x by grind) y
      rw [show -x * y = -(x * y) by grind, neg, neg] at this
      grind
    · rw [Semiring.zero_mul, zero, Semiring.zero_mul]
    · exact pos hx y
  refine ⟨⟨f, lt, add, mul, fun y => ?_⟩⟩
  obtain ⟨x, hx⟩ := exists_image k h y
  exact ⟨x, eq_of_cut k fun q => (cut x q).symm.trans (hx q).symm⟩

end Isomorphism
/-! ## Each definition keeps its meaning under an isomorphism -/

section Transport
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {M : Type} [Field M] [LE M] [LT M] [Std.IsLinearOrder M]
  [Std.LawfulOrderLT M] [OrderedRing M]

namespace Iso
variable (e : Iso K M)
include e

theorem inj {x y : K} (h : e.f x = e.f y) : x = y := by
  have a := e.lt (x := x) (y := y)
  have b := e.lt (x := y) (y := x)
  rw [h] at a b
  grind

theorem zero : e.f 0 = 0 := by
  have := e.add 0 0
  rw [show (0 : K) + 0 = 0 by grind] at this
  grind

theorem neg (x : K) : e.f (-x) = -e.f x := by
  have := e.add (-x) x
  rw [show -x + x = 0 by grind, e.zero] at this
  grind

theorem sub (x y : K) : e.f (x - y) = e.f x - e.f y := by
  rw [show x - y = x + -y by grind, e.add, e.neg]; grind

theorem pos {x : K} : 0 < e.f x ↔ 0 < x := by
  have := e.lt (x := 0) (y := x)
  rwa [e.zero] at this

theorem le {x y : K} : e.f x ≤ e.f y ↔ x ≤ y := by
  have := e.lt (x := y) (y := x)
  grind

theorem one : e.f 1 = 1 := by
  have a := e.mul 1 1
  rw [show (1 : K) * 1 = 1 by grind] at a
  have b := e.pos.mpr (OrderedRing.zero_lt_one (R := K))
  have z : e.f 1 * (e.f 1 - 1) = 0 := by grind
  rcases Field.of_mul_eq_zero z with z | z <;> grind

theorem nat (n : Nat) : e.f (n : K) = n := by
  induction n with
  | zero => rw [Semiring.natCast_zero, Semiring.natCast_zero, e.zero]
  | succ n ih => rw [Semiring.natCast_succ, Semiring.natCast_succ, e.add, e.one, ih]

theorem ofNat (n : Nat) : e.f (OfNat.ofNat n) = OfNat.ofNat n := by
  rw [Semiring.ofNat_eq_natCast, Semiring.ofNat_eq_natCast, e.nat]

theorem div {x y : K} (hy : y ≠ 0) : e.f (x / y) = e.f x / e.f y := by
  refine (div_eq (fun h => hy (e.inj (h.trans e.zero.symm))) ?_).symm
  rw [← e.mul, Field.div_mul_cancel hy]

theorem pow (x : K) (n : Nat) : e.f (x ^ n) = e.f x ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero, e.one]
  | succ n ih => rw [Semiring.pow_succ, Semiring.pow_succ, e.mul, ih]

/-- The isomorphism on points of the plane. -/
def point (p : K × K) : M × M := (e.f p.1, e.f p.2)

theorem point_inj {p q : K × K} (h : e.point p = e.point q) : p = q :=
  Prod.ext (e.inj (congrArg Prod.fst h)) (e.inj (congrArg Prod.snd h))

theorem point_surj (p : M × M) : ∃ q, e.point q = p := by
  obtain ⟨x, hx⟩ := e.surj p.1
  obtain ⟨y, hy⟩ := e.surj p.2
  exact ⟨(x, y), Prod.ext hx hy⟩

theorem list_surj (ps : List (M × M)) : ∃ qs : List (K × K), qs.map e.point = ps := by
  induction ps with
  | nil => exact ⟨[], rfl⟩
  | cons p ps ih =>
    obtain ⟨q, rfl⟩ := e.point_surj p
    obtain ⟨qs, rfl⟩ := ih
    exact ⟨q :: qs, rfl⟩

theorem area (a b c : K × K) :
    ErdosHammer.area (e.point a) (e.point b) (e.point c) = e.f (ErdosHammer.area a b c) := by
  simp only [ErdosHammer.area, point, e.sub, e.mul]

theorem convexPosition (s : List (K × K)) :
    ConvexPosition (s.map e.point) ↔ ConvexPosition s := by
  have form (u v : K) (p q : K × K) :
      0 < e.f u * ((e.point q).1 - (e.point p).1) + e.f v * ((e.point q).2 - (e.point p).2) ↔
        0 < u * (q.1 - p.1) + v * (q.2 - p.2) := by
    simp only [point, ← e.sub, ← e.mul, ← e.add]
    exact e.pos
  constructor
  · intro h p hp
    obtain ⟨u, v, l⟩ := h _ (List.mem_map_of_mem hp)
    obtain ⟨u, rfl⟩ := e.surj u
    obtain ⟨v, rfl⟩ := e.surj v
    exact ⟨u, v, fun q hq ne =>
      (form u v p q).mp (l _ (List.mem_map_of_mem hq) fun t => ne (e.point_inj t))⟩
  · intro h p' hp'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
    obtain ⟨u, v, l⟩ := h p hp
    refine ⟨e.f u, e.f v, fun q' hq' ne => ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
    exact (form u v p q).mpr (l q hq fun t => ne (congrArg _ t))

theorem generalPosition (ps : List (K × K)) :
    GeneralPosition (ps.map e.point) ↔ GeneralPosition ps := by
  constructor
  · intro ⟨nd, h⟩
    refine ⟨(List.pairwise_map.mp nd).imp fun ne t => ne (congrArg _ t),
      fun a ha b hb c hc ab ac bc z => ?_⟩
    refine h _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) _ (List.mem_map_of_mem hc)
      (fun t => ab (e.point_inj t)) (fun t => ac (e.point_inj t))
      (fun t => bc (e.point_inj t)) ?_
    rw [e.area, z, e.zero]
  · intro ⟨nd, h⟩
    refine ⟨List.pairwise_map.mpr (nd.imp fun ne t => ne (e.point_inj t)), ?_⟩
    intro a' ha' b' hb' c' hc' ab ac bc z
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    rw [e.area] at z
    exact h a ha b hb c hc (fun t => ab (congrArg _ t)) (fun t => ac (congrArg _ t))
      (fun t => bc (congrArg _ t)) (e.inj (z.trans e.zero.symm))

omit e in
theorem subsets_map {α β : Type} (g : α → β) (l : List α) :
    subsets (l.map g) = (subsets l).map (List.map g) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, subsets, ih, List.map_append, List.map_map]
    rfl

theorem convexSubsets (ps : List (K × K)) :
    convexSubsets (ps.map e.point) = ErdosHammer.convexSubsets ps := by
  unfold ErdosHammer.convexSubsets
  rw [subsets_map, List.countP_map]
  apply List.countP_congr
  intro s _
  simp only [Function.comp, decide_eq_true_eq]
  exact e.convexPosition s

theorem isLeastCount (n k : Nat) : IsLeastCount M n k ↔ IsLeastCount K n k := by
  constructor
  · rintro ⟨⟨ps, g, l, c⟩, low⟩
    obtain ⟨qs, rfl⟩ := e.list_surj ps
    refine ⟨⟨qs, (e.generalPosition qs).mp g, by simpa using l, by rw [← c, e.convexSubsets]⟩, ?_⟩
    intro rs g l
    have := low _ ((e.generalPosition rs).mpr g) (by simpa using l)
    rwa [e.convexSubsets] at this
  · rintro ⟨⟨ps, g, l, c⟩, low⟩
    refine ⟨⟨ps.map e.point, (e.generalPosition ps).mpr g, by simpa using l,
      by rw [e.convexSubsets, c]⟩, ?_⟩
    intro rs g l
    obtain ⟨qs, rfl⟩ := e.list_surj rs
    rw [e.convexSubsets]
    exact low qs ((e.generalPosition qs).mp g) (by simpa using l)

theorem isLog2 (L : Nat → K) : IsLog2 (fun n => e.f (L n)) ↔ IsLog2 L := by
  unfold IsLog2
  refine forall_congr' fun n => forall_congr' fun p => forall_congr' fun q =>
    forall_congr' fun _ => forall_congr' fun hq => ?_
  have := nat_pos (K := K) hq
  rw [← e.nat p, ← e.nat q, ← e.div (by grind), e.le]

theorem convergesTo {u : Nat → K} {c : K} (h : ConvergesTo u c) :
    ConvergesTo (fun n => e.f (u n)) (e.f c) := by
  intro ε pos
  obtain ⟨ε, rfl⟩ := e.surj ε
  obtain ⟨N, l⟩ := h ε (e.pos.mp pos)
  refine ⟨N, fun n hn => ?_⟩
  rw [← e.sub, ← e.add, e.lt, e.lt]
  exact l n hn

end Iso
end Transport
namespace MachineBridge
open EH26.ComputeMachine

def translate : Code → Program
  | .var i => .var i
  | .lam b => .fn (translate b)
  | .app f a => .app (translate f) (translate a)
  | .leaf => .leaf
  | .node a b => .node (translate a) (translate b)
  | .cse s l n => .split (translate s) (translate l) (translate n)

def value : Val → Value
  | .leaf => .leaf
  | .node a b => .node (value a) (value b)
  | .clo e b => .closure (value e) (translate b)

theorem lookup_value (e : Val) (i : Nat) : lookup (value e) i = value (look e i) := by
  induction i generalizing e with
  | zero => cases e <;> rfl
  | succ i ih => cases e <;> simp [value, lookup, look, ih]

/-- Every evaluation tree gives a depth bound valid for all larger budgets. -/
theorem simulate {e : Val} {p : Code} {v : Val} (h : Ev e p v) :
    ∃ d, ∀ n ≥ d, run n (value e) (translate p) = some (value v) := by
  induction h with
  | var i =>
    refine ⟨1, ?_⟩
    rintro (_ | n) hn
    · omega
    simp [translate, run, lookup_value]
  | lam | leaf =>
    refine ⟨1, ?_⟩
    rintro (_ | n) hn
    · omega
    rfl
  | app _ _ _ hf ha hb =>
    obtain ⟨f,hf⟩ := hf
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    refine ⟨max f (max a b) + 1, ?_⟩
    rintro (_ | n) hn
    · omega
    simp only [translate, run, hf n (by omega), ha n (by omega), value]
    exact hb n (by omega)
  | node _ _ ha hb | onLeaf _ _ ha hb | onNode _ _ ha hb =>
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    refine ⟨max a b + 1, ?_⟩
    rintro (_ | n) hn
    · omega
    simp only [translate, run, ha n (by omega), value]
    first | exact hb n (by omega) | simp [hb n (by omega)]

theorem value_num (n : Nat) : value (num n) = numeral n := by
  induction n <;> simp_all [num, numeral, value]

/-- Strip the pair and integer tags from a nonnegative rational. Each split
binds two variables. The denominator is therefore at index four at the end. -/
def unpack (p : Code) : Code :=
  .cse p .leaf (.cse (.var 1) .leaf (.cse (.var 1) .leaf
    (.cse (.var 2) .leaf (.cse (.var 1) .leaf (.node (.var 0) (.var 4))))))

theorem unpack_eval {e : Val} {p : Code} {a b : Nat}
    (h : Ev e p (Data.code (Int.ofNat a, b))) :
    Ev e (unpack p) (.node (num a) (num b)) := by
  exact Ev.onNode h (Ev.onNode (.var 1) (Ev.onNode (.var 1)
    (Ev.onNode (.var 2) (Ev.onNode (.var 1) (.node (.var 0) (.var 4))))))

theorem program_returns {f : Nat → Rat} (hc : Computable f)
    (hn : ∀ k, 0 ≤ (f k).num) :
    ∃ p : Program, ∀ k, Returns p k (f k).num.toNat (f k).den := by
  obtain ⟨p,hp⟩ := hc
  refine ⟨translate (unpack p), fun k => ?_⟩
  have h : Ev (.node (num k) .leaf) p (Data.code (Int.ofNat (f k).num.toNat, (f k).den)) := by
    have he : Int.ofNat (f k).num.toNat = (f k).num := Int.toNat_of_nonneg (hn k)
    rw [he]
    exact hp k
  obtain ⟨d,hd⟩ := simulate (unpack_eval h)
  exact ⟨d, by simpa only [value, value_num] using hd d (Nat.le_refl d)⟩

end MachineBridge
section Transfer
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {M : Type} [Field M] [LE M] [LT M] [Std.IsLinearOrder M]
  [Std.LawfulOrderLT M] [OrderedRing M]

/-- The result at a specified coefficient. -/
def Result (c : K) : Prop :=
  (∀ (F : Nat → Nat) (L : Nat → K), (∀ n, IsLeastCount K n (F n)) → IsLog2 L →
    ConvergesTo (fun n => L (F n) / L n ^ 2) c) ∧
  (∃ p : Program, ∀ k, ∃ a b : Nat, 0 < b ∧ Returns p k a b ∧
    c - 1 / 2 ^ k < (a : K) / (b : K) ∧ (a : K) / (b : K) < c + 1 / 2 ^ k) ∧
  3 / 8 ≤ c ∧ c ≤ 45373338733412 / 100000000000000

namespace Iso
variable (e : Iso K M)
include e

/-- In particular this works at n = 1 where log₂ n vanishes. -/
theorem divAll (x y : K) : e.f (x / y) = e.f x / e.f y := by
  by_cases h : y = 0
  · rw [h, Field.div_zero, e.zero, Field.div_zero]
  exact e.div h

theorem transferPremises
    (h : (∃ F : Nat → Nat, ∀ n, IsLeastCount K n (F n)) ∧ ∃ L : Nat → K, IsLog2 L) :
    (∃ F : Nat → Nat, ∀ n, IsLeastCount M n (F n)) ∧ ∃ L : Nat → M, IsLog2 L := by
  obtain ⟨⟨F,hF⟩,L,hL⟩ := h
  exact ⟨⟨F, fun n => (e.isLeastCount n _).mpr (hF n)⟩, _, (e.isLog2 L).mpr hL⟩

theorem transfer {c : K} (h : Result c) : Result (e.f c) := by
  obtain ⟨lim, ⟨p, hp⟩, lo, hi⟩ := h
  refine ⟨?_, ⟨p, ?_⟩, ?_, ?_⟩
  · intro F L hF hL
    obtain ⟨l, hl⟩ := Classical.axiomOfChoice (fun n => e.surj (L n))
    have eq : L = fun n => e.f (l n) := (funext hl).symm
    subst L
    have t := e.convergesTo (lim F l (fun n => (e.isLeastCount n _).mp (hF n))
      ((e.isLog2 l).mp hL))
    simpa only [e.divAll, e.pow] using t
  · intro k
    obtain ⟨a,b,hb,r,u,v⟩ := hp k
    refine ⟨a,b,hb,r,?_⟩
    simpa only [e.sub, e.add, e.divAll, e.pow, e.nat, e.ofNat] using
      And.intro (e.lt.mpr u) (e.lt.mpr v)
  · simpa only [e.divAll, e.ofNat] using e.le.mpr lo
  · simpa only [e.divAll, e.ofNat] using e.le.mpr hi

end Iso
end Transfer
namespace Concrete
open EH26 EH26.Sweep.Scalar.Field.Uni

theorem complete : Complete R := R.complete

theorem rat_div (a : Nat) {b : Nat} (hb : 0 < b) :
    (a : R) / (b : R) = R.rat ((a : Rat) / b) := by
  apply div_eq (by have := nat_pos (K := R) hb; grind)
  change R.rat a = _ * R.rat b
  rw [R.mul_rat, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hb))]

theorem count (ps : List (R × R)) : convexSubsets ps = Plane83.number ps := by
  have same : subsets ps = Geo.subsets ps := by
    induction ps <;> simp_all [subsets, Geo.subsets]
  unfold convexSubsets Plane83.number
  rw [same, List.countP_eq_length_filter]
  rfl

theorem general (ps : List (R × R)) : GeneralPosition ps ↔ Plane83.General ps := by
  have t (a b c : R × R) : area a b c = Plane83.turn a b c := by
    unfold area Plane83.turn
    grind
  unfold GeneralPosition Plane83.General
  simp only [t]
  exact and_congr_right' ⟨fun h a i b j c k x y z => h a i b j c k x z y,
    fun h a i b j c k x y z => h a i b j c k x z y⟩

theorem least (n k : Nat) : IsLeastCount R n k ↔ Plane83.Least n k := by
  simp only [IsLeastCount, Plane83.Least, count, general]

/-- A strict power comparison can be amplified to save one binary digit. -/
theorem amplify {x y : Nat} (h : x < y) : 2 * x ^ y ≤ y ^ y := by
  have step (m : Nat) : (x + m) * x ^ m ≤ x * y ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have a := Nat.mul_le_mul_right y ih
      have b := Nat.mul_le_mul_left (x + m) h
      rw [Nat.pow_succ, Nat.pow_succ]
      have c : (x + (m+1)) * x ≤ (x + m) * y := by grind
      rw [← Nat.mul_assoc x (y ^ m)]
      apply Nat.le_trans _ a
      rw [← Nat.mul_assoc, Nat.mul_right_comm, Nat.mul_right_comm (x+m)]
      exact Nat.mul_le_mul_right _ c
  by_cases z : x = 0
  · simp [z, Nat.zero_pow (show 0 < y by omega)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < x by omega)
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (step y)

theorem log_binary : IsLog2 Joint.binary := by
  intro n p q hn hq
  rw [rat_div p hq]
  refine ⟨fun l => ?_, Joint.lower_binary hn hq⟩
  apply Classical.byContradiction
  intro h
  have s := Nat.lt_of_not_ge h
  let m := 2^p
  have hm : 0 < m := Nat.pow_pos (by decide)
  have hp : 0 < p := by
    have := Nat.pow_pos (n := q) hn
    cases p <;> simp_all
  have pm : 0 < p*m := Nat.mul_pos hp hm
  have qm := Nat.mul_pos hq hm
  have b : n^(q*m) ≤ 2^(p*m-1) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [← Nat.pow_succ', show (p*m-1).succ = p*m by omega, Nat.pow_mul, Nat.pow_mul]
    exact amplify s
  have c := (Joint.le_rat _ _).mp (Std.le_trans l (Joint.upper_binary hn qm b))
  have e := Rat.mul_le_mul_of_nonneg_right c (Rat.natCast_nonneg (a := q*m))
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr qm)),
    Rat.natCast_mul, ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hq)),
    ← Rat.natCast_mul] at e
  have := Rat.natCast_le_natCast.mp e
  omega

theorem rat_fraction {r : Rat} (h : 0 ≤ r.num) :
    (r.num.toNat : R) / (r.den : R) = R.rat r := by
  rw [rat_div _ r.den_pos, ← Rat.intCast_natCast, Int.toNat_of_nonneg h]
  have m := Rat.divInt_eq_div r.num r.den
  rw [r.num_divInt_den, Rat.intCast_natCast] at m
  rw [← m]

theorem log {L : Nat → R} (h : IsLog2 L) : Plane83.IsLog2 L := by
  intro n p q hn hq
  have t := h n p q hn hq
  rw [rat_div p hq] at t
  refine ⟨t.mpr, fun u => ?_⟩
  change ¬ R.rat ((p:Rat)/q) < L n
  intro lt
  obtain ⟨r,a,b⟩ := R.dense lt
  have z := (R.lt_rat _ _).mp a
  have pos : 0 < r := by
    apply Std.lt_of_le_of_lt _ z
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr hq)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hq)), Rat.zero_mul]
    exact Rat.natCast_nonneg
  have np : (0:Int) < r.num := by simpa using (Rat.lt_iff 0 r).mp pos
  have d := rat_fraction (Int.le_of_lt np)
  have v := h n r.num.toNat r.den hn r.den_pos
  rw [d] at v
  have w := Joint.lower_binary hn r.den_pos (v.mp (Std.le_of_lt b))
  rw [← rat_div _ r.den_pos, d] at w
  have := Joint.upper_binary hn hq u
  grind

theorem unit (k : Nat) : (1:R) / 2^k = R.rat (1/((2^k:Nat):Rat)) := by
  have e := rat_div 1 (Nat.pow_pos (n := k) (by decide : 0 < 2))
  have t : ((2^k:Nat):R) = 2^k := by
    clear e
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.pow_succ, Semiring.natCast_mul, ih, Semiring.pow_succ]
      rfl
  rw [t] at e
  exact e

theorem result {c : R} {f : Nat → Rat}
    (lim : ∀ (F : Nat → Nat) (L : Nat → R), (∀ n, Plane83.Least n (F n)) →
      Plane83.IsLog2 L → ConvergesTo (fun n => L (F n) / L n ^ 2) c)
    (hc : ComputeMachine.Computable f)
    (fast : ∀ k ≤ 4, f k = 41436669366706/100000000000000)
    (acc : ∀ k, R.rat (f k) - R.rat (1/((2^k:Nat):Rat)) < c ∧
      c < R.rat (f k) + R.rat (1/((2^k:Nat):Rat)))
    (lo : R.rat (3/8) ≤ c) (hi : c ≤ R.rat (45373338733412/100000000000000)) : Result c := by
  have nn (k : Nat) : 0 ≤ (f k).num := by
    by_cases small : k ≤ 4
    · rw [fast k small]; decide +kernel
    have p : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k by omega)
    have d : (1:Rat) / ((2^k:Nat):Rat) ≤ 3/8 := by
      apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (Nat.pow_pos (n := k) (by decide : 0 < 2)))
      rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.pow_pos (n := k) (by decide : 0 < 2))))]
      have := Rat.natCast_le_natCast.mpr p
      grind
    have a := (Joint.le_rat _ _).mpr d
    have b := (acc k).2
    have pos : R.rat 0 < R.rat (f k) := by
      change (0:R) < _
      grind
    have np : 0 < (f k).num := by simpa using (Rat.lt_iff _ _).mp ((R.lt_rat _ _).mp pos)
    omega
  obtain ⟨p,hp⟩ := MachineBridge.program_returns hc nn
  refine ⟨fun F L h l => lim F L (fun n => (least n _).mp (h n)) (log l),
    ⟨p,fun k => ⟨_,_,(f k).den_pos,hp k,?_⟩⟩, ?_, ?_⟩
  · rw [unit, rat_fraction (nn k)]
    have := acc k
    grind
  · exact (rat_div 3 (by decide : 0 < 8)).symm ▸ lo
  · exact (rat_div 45373338733412 (by decide : 0 < 100000000000000)).symm ▸ hi

end Concrete
open EH26.Sweep.Scalar.Field.Uni

theorem real_numbers_exist :
    ∃ (K : Type) (_ : Field K) (_ : LE K) (_ : LT K) (_ : Std.IsLinearOrder K)
      (_ : Std.LawfulOrderLT K) (_ : OrderedRing K), Complete K :=
  ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Concrete.complete⟩

section
variable (K : Type) [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

theorem least_count_and_log_exist (h : Complete K) :
    (∃ F : Nat → Nat, ∀ n, IsLeastCount K n (F n)) ∧ ∃ L : Nat → K, IsLog2 L := by
  obtain ⟨e⟩ := exists_iso Concrete.complete h
  exact e.transferPremises ⟨⟨_,fun n => (Concrete.least n _).mpr
    (EH26.Plane83.premises.1 n)⟩, _, Concrete.log_binary⟩

theorem limit_exists_computable_bounds (h : Complete K) :
    ∃ c : K,
      (∀ (F : Nat → Nat) (L : Nat → K), (∀ n, IsLeastCount K n (F n)) → IsLog2 L →
        ConvergesTo (fun n => L (F n) / L n ^ 2) c) ∧
      (∃ p : Program, ∀ k, ∃ a b : Nat, 0 < b ∧ Returns p k a b ∧
        c - 1 / 2 ^ k < (a : K) / (b : K) ∧ (a : K) / (b : K) < c + 1 / 2 ^ k) ∧
      3 / 8 ≤ c ∧ c ≤ 45373338733412 / 100000000000000 := by
  obtain ⟨e⟩ := exists_iso Concrete.complete h
  obtain ⟨c,lim,⟨f,hc,_,fast,acc⟩,lo,hi,_⟩ := EH838.Round88.limit_computable_interval
  exact ⟨e.f c, e.transfer (Concrete.result lim hc
    (fun k hk => (fast k hk).trans EH838.Round88.measured.2.2.1) acc lo hi)⟩

end
end ErdosHammer
