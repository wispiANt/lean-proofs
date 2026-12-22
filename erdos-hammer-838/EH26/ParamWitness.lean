module

public import EH26.ParamRecorded

/-! Connect the actual source and census representation to the finite
parameter boundary. The witnesses do not carry a Register or Plan. -/

@[expose] public section
namespace EH26.Param
open Registers Erdos838.Core Erdos838.Extraction EH25.Geo EH25.Opt
open Registers.Process

variable {k n G Z d A m C K : Nat} {ρ e ε : Rat}

structure Witness (S : Band.Source k d) (hm : 0 < m) (ρ : Rat) (G Z A C K : Nat) where
  X : Type
  I : Type
  eq : DecidableEq I
  a : @Account X I eq
  p : Pruning (X × Nat)
  w : I → Local S hm ρ G Z A (cap k)
  slots : a.slots = List.range ((k-1)*Z)
  joint : @Joint X I eq a (fun i => (w i).r.T)
    (fun i => empirical (w i).r.L.trees (w i).r.L.nt) p S.F.q
  generated : ∀ i t, Occurs (compile p.fresh p.xs p.pos).trees (joint.tree i t)
  removed : ∀ i t, (w i).history.removed t ≤ p.removed (joint.tree i t)
  leaf : ∀ i, (w i).r.T → (w i).r.X → X × Nat
  counted : ∀ i t, Counted (joint.tree i t) ((w i).r.L.rows t) (leaf i t)
  pre : Nat → List (Test (X × Nat))
  mid : Nat → List (Test (X × Nat))
  clock : ∀ s ∈ a.slots, ∃ rest, p.fresh = (pre s ++ mid s) ++ rest
  inlet : ∀ i s, s ∈ a.slots → ∀ t,
    Names (pre s) ((w i).r.L.rows t) (leaf i t) ((w i).r.L.history s t)
  outlet : ∀ i s, s ∈ a.slots → ∀ t,
    Names (pre s ++ mid s) ((w i).r.L.rows t) (leaf i t) ((w i).r.L.branch s t)
  byBand : ∀ x ∈ a.xs, ∀ s ∈ a.slots, @Account.fresh X I eq a s x =
    prod (List.range S.F.q) (fun j =>
      odds (pre s ++ mid s) p.xs p.pos (x,j) / odds (pre s) p.xs p.pos (x,j))
  r : Nat
  used : 0 < r
  sampled : @Sampling X I eq a r S.F.q d
  exits : @Exits X I eq a S.F.q (cap k) d (fun i => Extract.increment (w i).c.windows.used)
  costs : total a.xs (fun x => (exits.g x:Rat)) ≤ (a.xs.length:Rat)*gain (cap k) C S.F.q d
  cuts : Cheap p (cap k) ((k-1)*Z) C K S.F.q d ρ

namespace Witness
variable {S : Band.Source k d} {hm : 0 < m} (z : Witness S hm ρ G Z A C K)
    (hk : 8 ≤ k) (hd : 0 < d) (hg : G ≤ S.F.q)
    (u : Choice k n (cap k) ρ e G Z) (marg : (A:Rat)*radius m ≤ ρ*e)
    (tol : ε ≤ Extract.unit k/(Z:Rat))

theorem inside (i : z.I) {s : Nat} (hs : s ∈ @Account.slots z.X z.I z.eq z.a) : s ∈ (z.w i).r.L.clock := by
  rwa [(z.w i).clock_eq,← z.slots]

noncomputable def plan : @Plan z.X z.I z.eq k n m d ε z.a z.p S.F.q
    (fun i => (z.w i).register hk hd hg u marg tol) := by
  letI := z.eq
  exact {
    joint := z.joint
    generated := z.generated
    removed := z.removed
    bands _ := rfl
    slots i := by
      change List.range (z.w i).c.windows.stop = _
      rw [z.slots,Extract.Intervals.stop,(z.w i).size]
    N i := (z.w i).r.L.N
    slot i := (z.w i).r.L.slot
    leaf := z.leaf
    counted := z.counted
    pre := z.pre
    mid := z.mid
    clock := z.clock
    inlet := z.inlet
    outlet := z.outlet
    byBand := z.byBand
    loads i s hs := (z.w i).slot_load hk hd hg u marg tol (z.inside i hs)
  }

noncomputable def raw : Raw k n m d ((k-1)*Z) A C K ε ρ where
  X := z.X
  I := z.I
  eq := z.eq
  a := z.a
  p := z.p
  q := S.F.q
  R i := (z.w i).register hk hd hg u marg tol
  data := z.plan hk hd hg u marg tol
  r := z.r
  used := z.used
  sampled := z.sampled
  exits := z.exits
  clock := by rw [z.slots,List.length_range]
  few i _ s hs := (z.w i).letters s (z.inside i hs)
  costs := z.costs
  cuts := z.cuts

end Witness
end EH26.Param
