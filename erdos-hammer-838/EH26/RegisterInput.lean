module

public import EH26.RegisterUniform

/-! Connecting the empirical tree ledger and the two estimates on which
first-register selection depends. -/

@[expose] public section
namespace EH26.Registers
open Erdos838.Core Erdos838.Extraction EH25.Geo
open Extract (Register Slot penalty tol)
variable {X I : Type} [DecidableEq I] {k n m d : Nat} {ε : Rat}

structure Rows (a : Account X I) (p : Pruning (X × Nat)) (q : Nat)
    (R : I → Register k n m d ε) where
  joint : Joint a (fun i => (R i).P.T) (fun i => (R i).P.c.law) p q
  removed : ∀ i t, (R i).history.removed t ≤ p.removed (joint.tree i t)
  bands : ∀ i, (R i).bands.q = q
  slots : ∀ i, (R i).slots = a.slots
  N : I → Nat
  slot : ∀ i s, Slot (R i).P.c.trees (R i).P.c.rows
    ((R i).P.c.history s) ((R i).P.c.branch s) (N i)
  leaf : ∀ i, (R i).P.T → (R i).P.X → X × Nat
  actual : ∀ i t, ∀ f : X × Nat → Rat,
    ((N i):Rat)*(joint.tree i t).mean f =
      total ((R i).P.c.rows t) (fun y => f (leaf i t y))
  charge : Nat → X → Nat → Rat
  byBand : ∀ x ∈ a.xs, ∀ s ∈ a.slots, a.fresh s x = prod (List.range q) (charge s x)
  matchRow : ∀ i s, s ∈ a.slots → ∀ t, ∀ y ∈ (R i).P.c.rows t,
    Account.mass (R i) s t y = charge s (leaf i t y).1 (leaf i t y).2
  loads : ∀ i s, s ∈ a.slots → (R i).load s =
    (R i).P.scale * (R i).P.c.law.mean ((slot i s).units m)

namespace Rows
variable {a : Account X I} {p : Pruning (X × Nat)} {q : Nat} {R : I → Register k n m d ε}
    (z : Rows a p q R)

def census (i : I) (s : Nat) (hs : s ∈ a.slots) : a.Census i (R i) s where
  N := z.N i
  slot := z.slot i s
  charge := z.charge s
  byBand x hx := by rw [z.bands]; exact z.byBand x (List.mem_filter.mp hx).1 s hs
  loads := z.loads i s hs
  marginal f := by
    rw [z.bands]
    exact z.joint.marginal i _ (R i).P.c.nt rfl (R i).P.c.rows (z.N i)
      (z.leaf i) (fun t _ => z.actual i t) _ _ (fun t _ => z.matchRow i s hs t) f

def precision (i : I) (s : Nat) :=
  ((R i).bands.q:Rat)*a.weight i*((z.slot i s).error m/((z.N i):Rat))

def pathBudget {a : Account X I} (δ : X → Nat → Rat) := total a.xs fun x => total a.slots (δ x)

theorem concentration {r bits : Nat} (hm : 0 < m) (c : a.Selection r bits)
    (δ : X → Nat → Rat)
    (path : ∀ x ∈ a.xs, ∀ s ∈ a.slots, Box (a.old s x) (d*(R (a.cls x)).length s) (δ x s)) :
    (r:Rat)*d*a.xs.length*a.law.mean (fun i => (R i).variation) ≤
    (bits:Rat) + 3*r*(pathBudget (a:=a) δ+a.sum z.precision) := by
  have v := a.variation c d (fun i => (R i).length) (fun i => (R i).load)
    (fun i s => total (part a.xs a.cls i) (fun x => δ x s)) z.precision
    (fun i _ s hs => a.old_box d (fun j => (R j).length) δ path i s hs) (fun i _ s hs => (z.census i s hs).box hm)
  rw [a.path_error] at v
  simp only [Register.variation,z.slots]
  exact v

include z in
theorem deleted :
    a.law.mean (fun i => (R i).P.c.law.mean (R i).history.removed) ≤ (p.B:Rat)*p.ρ+p.extra :=
  z.joint.removed _ z.removed

/-- The finite estimate has sufficient room for
the two Markov selections in Extract.Experiment.pick. -/
def experiment {r bits b : Nat} (hd : 0 < d) (hm : 0 < m) (hr : 0 < r)
    (c : a.Selection r bits) (δ : X → Nat → Rat)
    (path : ∀ x ∈ a.xs, ∀ s ∈ a.slots, Box (a.old s x) (d*(R (a.cls x)).length s) (δ x s))
    (slack : 2*((bits:Rat)+3*r*(pathBudget (a:=a) δ+a.sum z.precision)) ≤
      (r:Rat)*d*a.xs.length*ε)
    (small : 2*penalty b*((p.B:Rat)*p.ρ+p.extra) ≤ tol k) :
    Extract.Experiment k n m d b ε where
  X := I
  law := a.law
  atClass := R
  slots := by
    apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos
      (Rat.mul_pos (Rat.natCast_pos.mpr hr) (Rat.natCast_pos.mpr hd)) (Rat.natCast_pos.mpr a.pos))
    have := z.concentration hm c δ path
    grind
  pruning := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left z.deleted
      (Rat.mul_nonneg (by decide) (Extract.penalty_pos b))) small

end Rows
end EH26.Registers
