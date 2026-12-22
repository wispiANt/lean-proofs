module

public import EH26.ExtractChain

/-! Choose one integer certificate and one rate across all slots of
a first-register class. The intercept pays for the groups, series error,
and one bit of rounding. -/

@[expose] public section
namespace EH26.Extract
open EH25.Opt Erdos838.Core EH25.Geo

variable {T X : Type} {ts : List T} {rows : T → List X} {a b : T → X → Nat} {N : Nat}

def Slot.forecast (s : Slot ts rows a b N) (m : Nat) :=
  (N:Rat)*total ts (s.units m) + ts.length*s.error m

theorem Slot.forecast_nn (s : Slot ts rows a b N) {m : Nat} (hm : 0 < m) :
    0 ≤ s.forecast m := by
  have h (t : T) (ht : t ∈ ts) : 0 ≤ (N:Rat)*s.units m t + s.error m := by
    have v := (Log.conditional_test (rows t) s.as s.bs (a t) (b t)
      (by rw [s.count _ ht]; exact s.many) s.first s.last (s.old _ ht) (s.new _ ht)
      (s.refine _ ht) 1 0 m hm).1 (by
        rw [Rat.pow_one,Rat.pow_zero]; exact like_le ..)
    rw [s.count _ ht,Rat.natCast_ofNat,Rat.natCast_ofNat,Rat.one_mul] at v
    exact v
  have u := total_nonneg _ _ h
  rw [total_add,total_mul,total_const] at u
  exact u

/-- The activity witness is a pair of heavy cells. Off-clock indices
may repeat an arbitrary slot, so that Class can use Nat slot names. -/
structure Ledger (T X : Type) where
  trees : List T
  nt : 0 < trees.length
  supported : ∀ t, t ∈ trees
  rows : T → List X
  N : Nat
  history : Nat → T → X → Nat
  branch : Nat → T → X → Nat
  slots : T → List Nat
  group : T → Nat
  width : Nat
  sparse : ∀ t, (slots t).length+1 ≤ width
  cutoff : Nat
  positive : 0 < cutoff
  split : ∀ t, ∀ s ∈ slots t, Split (rows t) (history s t) (branch s t) cutoff
  slot : ∀ s, Slot trees rows (history s) (branch s) N
  clock : List Nat
  ne : clock ≠ []
  cover : ∀ s m, ∃ j ∈ clock, (slot s).forecast m ≤ (slot j).forecast m
  groups : Rat
  nn : 0 ≤ groups
  balance : ∀ g, ((trees.filter (fun t => decide (group t = g))).length:Rat) ≤
    (trees.length:Rat)*groups

namespace Ledger
variable (L : Ledger T X)

def denom := (L.cutoff:Rat)*L.trees.length

theorem denom_pos : 0 < L.denom :=
  Rat.mul_pos (Rat.natCast_pos.mpr L.positive) (Rat.natCast_pos.mpr L.nt)

def rate (bits : Nat) := L.groups + bits/L.denom

def base (e : Rat) := L.groups + ((L.trees.length:Rat)*e+1)/L.denom

def slope (scale : Rat) := (L.N:Rat) / ((L.cutoff:Rat)*scale)

def normLoad (m : Nat) (scale : Rat) (s : Nat) :=
  scale*(empirical L.trees L.nt).mean ((L.slot s).units m)

theorem group_le (bits : Nat) : L.groups ≤ L.rate bits := by
  have := div_nn (Rat.natCast_nonneg (a:=bits)) L.denom_pos
  unfold rate; grind

theorem small (bits : Nat) : (bits:Rat) ≤ L.cutoff*((L.trees.length:Rat)*L.rate bits) := by
  have z := Rat.mul_nonneg (Rat.le_of_lt L.denom_pos) L.nn
  have e := Rat.div_mul_cancel (a:=(bits:Rat)) (Rat.ne_of_gt L.denom_pos)
  rw [← Rat.mul_assoc]
  change (bits:Rat) ≤ L.denom * L.rate bits
  unfold rate
  grind

theorem calibrate {m s bits : Nat} {e scale : Rat} (p : 0 < scale)
    (over : (bits:Rat) ≤ (L.slot s).forecast m+1) (error : (L.slot s).error m ≤ e) :
    L.rate bits ≤ L.base e + L.slope scale * L.normLoad m scale s := by
  let h := (L.slot s).units m
  have atScale : L.slope scale * (L.cutoff*scale) = L.N :=
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos (Rat.natCast_pos.mpr L.positive) p))
  have mean : (L.trees.length:Rat)*(empirical L.trees L.nt).mean h = total L.trees h := by
    rw [empirical_mean,← Rat.mul_assoc,
      Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr L.nt)),Rat.one_mul]
  have t : (L.slope scale * L.normLoad m scale s) * L.denom = (L.N:Rat)*total L.trees h := by
    rw [← atScale,← mean]
    unfold denom normLoad h
    grind
  have a := Rat.div_mul_cancel (a:=(bits:Rat)) (Rat.ne_of_gt L.denom_pos)
  have b := Rat.div_mul_cancel (a:=(L.trees.length:Rat)*e+1) (Rat.ne_of_gt L.denom_pos)
  have c := Rat.mul_le_mul_of_nonneg_left error (Rat.natCast_nonneg (a:=L.trees.length))
  apply Rat.le_of_mul_le_mul_right _ L.denom_pos
  unfold rate base
  unfold Slot.forecast at over
  unfold h at t
  grind

structure Settings (m : Nat) where
  peak : Nat
  inside : peak ∈ L.clock
  bits : Nat
  fits : (bits:Rat) ≤ (L.slot peak).forecast m + 1
  room : ∀ s, (L.slot s).forecast m < bits

theorem settings {m : Nat} (hm : 0 < m) : Nonempty (L.Settings m) := by
  obtain ⟨s,hs,b⟩ := Geo.maximum L.clock (fun i => (L.slot i).forecast m) L.ne
  obtain ⟨l,u⟩ := one_floor _ 1 ((L.slot s).forecast_nn hm)
  rw [Rat.natCast_ofNat,Rat.mul_one] at l u
  refine ⟨s,hs,((L.slot s).forecast m).floor.toNat+1,?_,?_⟩
  · rw [Rat.natCast_add,Rat.natCast_ofNat]; grind
  · intro i
    obtain ⟨j,hj,e⟩ := L.cover i m
    have v : (L.slot i).forecast m ≤ (L.slot s).forecast m := Rat.le_trans e (b _ hj)
    rw [Rat.natCast_add,Rat.natCast_ofNat]
    grind

def calibrated {m : Nat} (hm : 0 < m) (a : L.Settings m) :
    EH25.Geo.Class T X Nat Nat Nat Nat where
  trees := L.trees
  nt := L.nt
  supported := L.supported
  rows := L.rows
  history := L.history
  branch := L.branch
  slots := L.slots
  group := L.group
  width := L.width
  sparse := L.sparse
  k := L.cutoff
  positive := L.positive
  split := L.split
  bits := a.bits
  entropy s := (L.slot s).certificate hm (a.room s)
  rate := L.rate a.bits
  nonnegative := Rat.le_trans L.nn (L.group_le _)
  groups g := Rat.le_trans (L.balance g) (Rat.mul_le_mul_of_nonneg_left
    (L.group_le _) Rat.natCast_nonneg)
  small := L.small _

end Ledger
end EH26.Extract
