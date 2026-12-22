module

public import EH25.OptBits

/-! Interface of the counting half of c ≥ 3/8.

A column of size (A,B,K) is given by a finite list `is` of leaves with rational
weights `w` of total 1 and, for each level j = 0,...,K, a partition of the leaves
into blocks with labels `block j x` in the list `bs`. The partitions get coarser
with j and level K has one block. A node of stage j+1 is a block of level j+1 and
its children are the blocks of level j inside it. With an `EH25.Opt.Code` take
`block j = Code.prior j`, so x, x' share a block of level j iff `edge x x' ≤ j`,
and `is = bs = padded letters`, `w = pad letters law`.

Leaves of weight 0 are ignored: no hypothesis is needed for them, except that
their labels lie in `bs`.

`Below f g` (project notion, EH25.OptBits) means f n ≤ g n + C/n for some
constant C and all n > 0. `atom n x` tends to -x log₂ x at that rate. -/

@[expose] public section
namespace Count
open Erdos838.Core EH25.Opt EH25.Opt.Log

variable {ι β : Type} [DecidableEq β]

/-- Entropy of the partition of level j, with the project's truncated atoms.
For the padded letters of a code this is `partitionH letters (padded letters) (prior j) (atom n) law`. -/
def level (is : List ι) (bs : List β) (block : Nat → ι → β) (w : ι → Rat) (j n : Nat) : Rat :=
  total bs fun b => atom n (merge is (block j) w b)

structure Column (A B K : Nat) (is : List ι) (bs : List β) (block : Nat → ι → β)
    (w : ι → Rat) (y : ι → Nat → Nat) : Prop where
  nodup : bs.Nodup
  labels : ∀ j ≤ K, ∀ x ∈ is, block j x ∈ bs
  nonneg : ∀ x ∈ is, 0 ≤ w x
  mass : total is w = 1
  /-- blocks of level j refine blocks of level j+1 -/
  coarse : ∀ j < K, ∀ x ∈ is, ∀ x' ∈ is, 0 < w x → 0 < w x' →
    block j x = block j x' → block (j+1) x = block (j+1) x'
  root : ∀ x ∈ is, ∀ x' ∈ is, 0 < w x → 0 < w x' → block K x = block K x'
  start : ∀ x ∈ is, 0 < w x → y x 0 = 0
  stop : ∀ x ∈ is, 0 < w x → y x (A+B) = A
  step : ∀ x ∈ is, 0 < w x → ∀ t < A+B, y x t ≤ y x (t+1) ∧ y x (t+1) ≤ y x t + 1
  /-- the common test of two children of a node of stage j+1. All leaves of one
  child are at most X at time t and all leaves of the other at least X+j+1. -/
  test : ∀ j < K, ∀ x ∈ is, ∀ x' ∈ is, 0 < w x → 0 < w x' →
    block (j+1) x = block (j+1) x' → block j x ≠ block j x' →
    ∃ t ≤ A+B, ∃ X,
      ((∀ z ∈ is, 0 < w z → block j z = block j x → y z t ≤ X) ∧
        (∀ z ∈ is, 0 < w z → block j z = block j x' → X + (j+1) ≤ y z t)) ∨
      ((∀ z ∈ is, 0 < w z → block j z = block j x' → y z t ≤ X) ∧
        (∀ z ∈ is, 0 < w z → block j z = block j x → X + (j+1) ≤ y z t))

/-- Counting theorem: Σ_{j=1}^{K} min(j,R)² e_j ≤ R T, where e_{j+1} = level j - level (j+1). -/
def Full : Prop :=
  ∀ {ι β : Type} [DecidableEq β] {A B K : Nat} {is : List ι} {bs : List β}
    {block : Nat → ι → β} {w : ι → Rat} {y : ι → Nat → Nat},
    Column A B K is bs block w y → ∀ R, 1 ≤ R → R ≤ K →
    Below (fun n => total (List.range K) fun j =>
        ((min (j+1) R : Nat) : Rat)^2 * (level is bs block w j n - level is bs block w (j+1) n))
      (fun _ => (R:Rat) * ((A+B : Nat) : Rat))

end Count
