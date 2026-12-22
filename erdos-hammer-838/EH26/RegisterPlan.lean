module

public import EH26.RegisterInput
public import EH26.RegisterPosterior

/-! Plan of prefix questions. The census-to-trajectory equality of
branch probabilities is proved from the two partition names. -/

@[expose] public section
namespace EH26.Registers
open Erdos838.Core Erdos838.Extraction EH25.Geo Process
open Extract (Register Slot penalty tol)
variable {X I : Type} [DecidableEq I] {k n m d : Nat} {ε : Rat}

structure Plan (a : Account X I) (p : Pruning (X × Nat)) (q : Nat)
    (R : I → Register k n m d ε) where
  joint : Joint a (fun i => (R i).P.T) (fun i => (R i).P.c.law) p q
  generated : ∀ i t, Occurs (compile p.fresh p.xs p.pos).trees (joint.tree i t)
  removed : ∀ i t, (R i).history.removed t ≤ p.removed (joint.tree i t)
  bands : ∀ i, (R i).bands.q = q
  slots : ∀ i, (R i).slots = a.slots
  N : I → Nat
  slot : ∀ i s, Slot (R i).P.c.trees (R i).P.c.rows
    ((R i).P.c.history s) ((R i).P.c.branch s) (N i)
  leaf : ∀ i, (R i).P.T → (R i).P.X → X × Nat
  counted : ∀ i t, Counted (joint.tree i t) ((R i).P.c.rows t) (leaf i t)
  pre : Nat → List (Test (X × Nat))
  mid : Nat → List (Test (X × Nat))
  clock : ∀ s ∈ a.slots, ∃ rest, p.fresh = (pre s ++ mid s) ++ rest
  inlet : ∀ i s, s ∈ a.slots → ∀ t,
    Names (pre s) ((R i).P.c.rows t) (leaf i t) ((R i).P.c.history s t)
  outlet : ∀ i s, s ∈ a.slots → ∀ t,
    Names (pre s ++ mid s) ((R i).P.c.rows t) (leaf i t) ((R i).P.c.branch s t)
  byBand : ∀ x ∈ a.xs, ∀ s ∈ a.slots, a.fresh s x = prod (List.range q) (fun j =>
    odds (pre s ++ mid s) p.xs p.pos (x,j) / odds (pre s) p.xs p.pos (x,j))
  loads : ∀ i s, s ∈ a.slots → (R i).load s =
    (R i).P.scale * (R i).P.c.law.mean ((slot i s).units m)

namespace Plan
variable {a : Account X I} {p : Pruning (X × Nat)} {q : Nat} {R : I → Register k n m d ε}
    (z : Plan a p q R)

def rows : Rows a p q R where
  joint := z.joint
  removed := z.removed
  bands := z.bands
  slots := z.slots
  N := z.N
  slot := z.slot
  leaf := z.leaf
  actual i t f := by
    rw [← (z.slot i 0).count t ((R i).P.c.supported t)]
    exact (z.counted i t).actual f
  charge s x j := odds (z.pre s ++ z.mid s) p.xs p.pos (x,j) / odds (z.pre s) p.xs p.pos (x,j)
  byBand := z.byBand
  matchRow i s hs t y hy := by
    obtain ⟨rest,e⟩ := z.clock s hs
    have ht := z.generated i t
    rw [e] at ht
    exact (z.counted i t).conditional ht (z.inlet i s hs t) (z.outlet i s hs t) hy
  loads := z.loads

end Plan

/-- Sufficient quantitative input at a fixed dyadic exponent. -/
structure Input (k n m d b : Nat) (ε : Rat) where
  X : Type
  I : Type
  eq : DecidableEq I
  a : @Account X I eq
  p : Pruning (X × Nat)
  q : Nat
  R : I → Register k n m d ε
  data : @Plan X I eq k n m d ε a p q R
  r : Nat
  bits : Nat
  large : 0 < d
  precision : 0 < m
  used : 0 < r
  selected : @Account.Selection X I eq a r bits
  δ : X → Nat → Rat
  path : ∀ x ∈ a.xs, ∀ s ∈ a.slots, Box (@Account.old X I eq a s x) (d*(R (a.cls x)).length s) (δ x s)
  slack : letI := eq
    2*((bits:Rat)+3*r*(Rows.pathBudget (a:=a) δ+a.sum data.rows.precision)) ≤
      (r:Rat)*d*a.xs.length*ε
  small : 2*penalty b*((p.B:Rat)*p.ρ+p.extra) ≤ tol k

def Input.experiment {b : Nat} (w : Input k n m d b ε) : Extract.Experiment k n m d b ε :=
  letI := w.eq
  w.data.rows.experiment w.large w.precision w.used w.selected w.δ w.path w.slack w.small

end EH26.Registers
