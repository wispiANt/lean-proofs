module

public import EH26.RegisterScale

/-! Charge a first-register class using the empirical leaf census in
Extract.Register. It suffices to match the single-path distribution
of the product of conditional branch probabilities in each slot. -/

@[expose] public section
namespace EH26.Registers.Account
open EH25.Geo Erdos838.Core EH26.Extract
variable {X I : Type} [DecidableEq I] (a : Account X I)
variable {k n m d : Nat} {ε : Rat}

def mass (R : Register k n m d ε) (s : Nat) (t : R.P.T) (x : R.P.X) :=
  prob (R.P.c.rows t) (R.P.c.history s t) (R.P.c.branch s t) x (R.P.c.branch s t x)

structure Census (i : I) (R : Register k n m d ε) (s : Nat) where
  N : Nat
  slot : Slot R.P.c.trees R.P.c.rows (R.P.c.history s) (R.P.c.branch s) N
  charge : X → Nat → Rat
  byBand : ∀ x ∈ part a.xs a.cls i,
    a.fresh s x = prod (List.range R.bands.q) (charge x)
  loads : R.load s = R.P.scale * R.P.c.law.mean (slot.units m)
  marginal : ∀ f : Rat → Rat,
    (((N*R.P.c.trees.length:Nat):Rat) * total (part a.xs a.cls i) (fun x =>
      total (List.range R.bands.q) (fun j => f (charge x j)))) =
    (((R.bands.q*(part a.xs a.cls i).length:Nat):Rat) * total R.P.c.trees (fun t =>
      total (R.P.c.rows t) (fun x => f (mass R s t x))))

namespace Census
variable {a} {i : I} {R : Register k n m d ε} {s : Nat} (z : a.Census i R s)

def error := (R.bands.q:Rat)*a.weight i*(z.slot.error m/(z.N:Rat))

theorem identity :
    (a.grouped a.fresh i s)^(z.N*R.P.c.trees.length) =
    (prod R.P.c.trees (fun t => like (R.P.c.rows t) (R.P.c.history s t) (R.P.c.branch s t)))^
      (R.bands.q*(part a.xs a.cls i).length) := by
  unfold grouped
  rw [prod_eq _ _ (fun x => prod (List.range R.bands.q) (z.charge x)) z.byBand]
  exact table_match _ (fun _ => List.range R.bands.q) z.charge _ R.P.c.rows (mass R s)
    _ _ z.marginal

private theorem main_eq :
    (((R.bands.q*(part a.xs a.cls i).length:Nat):Rat) *
      (z.N * total R.P.c.trees (z.slot.units m))) =
    ((z.N*R.P.c.trees.length:Nat):Rat) * (d*a.weight i*R.load s) := by
  have e : (R.P.c.trees.length:Rat)*R.P.c.law.mean (z.slot.units m) =
      total R.P.c.trees (z.slot.units m) := by
    rw [Class.law,empirical_mean,← Rat.mul_assoc,
      Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr R.P.c.nt)),Rat.one_mul]
  rw [← e,z.loads,weight,freq_len,Rat.natCast_mul,Rat.natCast_mul,← R.bands.scale_eq]
  grind

private theorem error_eq :
    (((R.bands.q*(part a.xs a.cls i).length:Nat):Rat) *
      (R.P.c.trees.length * z.slot.error m)) =
    ((z.N*R.P.c.trees.length:Nat):Rat) * z.error := by
  have h := Rat.div_mul_cancel (a:=z.slot.error m) (Rat.ne_of_gt (Rat.natCast_pos.mpr z.slot.many))
  rw [error,weight,freq_len,Rat.natCast_mul,Rat.natCast_mul]
  grind

theorem box (hm : 0 < m) :
    Box (a.grouped a.fresh i s) (d*a.weight i*R.load s) z.error := by
  obtain ⟨p,u⟩ := a.fresh_range i s
  apply Box.root (Nat.mul_pos z.slot.many R.P.c.nt) p u
  rw [z.identity,← z.main_eq,← z.error_eq]
  exact (Box.slot z.slot hm).pow _

end Census
end EH26.Registers.Account
