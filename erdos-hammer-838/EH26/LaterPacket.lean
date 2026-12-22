module

public import EH26.LaterSource

/-! The actual paired provider, screened rows, and entrance. The
bound stops before branching in the new slot. -/

@[expose] public section
noncomputable section
namespace EH26.Later
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Registers.Process Laws Laws.Source EH25.Geo
open Packets
open EH25.Opt (cap)
open Cells.Scale (dyad cost width)
open scoped Classical
variable {k d C G Z a : Nat} {S : Band.Source k d} {hz : 0 < Z}
    {ρ : Rat} (g : Slack.Provider S.F C) (w : (base g hz).Sample)
    (h : Ready k G d hz) (p : 0 < ρ)

abbrev tape := (blueprint g w h).pairedTape
abbrev src := (blueprint g w h).pairedRun g
abbrev rows := ((base g hz).mixed w).ys
abbrev word (a : Nat) (x : Row) := (tape g w h).word a x.1.1
abbrev bits (k G d : Nat) (hz : 0 < Z) (a : Nat) :=
  2*cost (system k G hz).K (cap k) (Packets.scale k G d hz) a
abbrev codeAt (a : Nat) := (bare (src g w h) w).key (gate S a)

theorem packet_lock (ha : a < (k-1)*Z) :
    Interlock ((src g w h).fresh w) (bare (src g w h) w)
      (word g w h a) (List.range (gate S a)) := by
  apply lock
  intro j hj x y e
  have b : Slack.Slots.index S j + 1 ≤ a := by
    have lt := List.mem_range.mp hj
    rw [Slack.Slots.index]
    have m : 0 < Slack.Slots.len d*S.F.q :=
      Nat.mul_pos (by unfold Slack.Slots.len Observe.block; omega) S.F.many
    apply (Nat.div_lt_iff_lt_mul m).mpr
    rw [gate,Observe.beginAt,← Nat.mul_assoc,Nat.mul_comm 2 a,Nat.mul_assoc] at lt
    simpa only [Slack.Slots.len,Nat.mul_assoc] using lt
  exact (tape g w h).shrink b (Nat.le_of_lt ha) e

theorem paid {P : Row → Prop} (live : ∀ x, P x → (prune g w h p).erase x = false)
    (ha : a < (k-1)*Z) (pos : 0 < a) :
    Paid (rows g w) P ((base g hz).questions w ((base g hz).mixed w) true)
      (word g w h a) (bits k G d hz a) := by
  cases a with
  | zero => contradiction
  | succ i =>
    intro x _ ok f hf
    let s := src g w h
    let v := s.segment w (tape g w h) i
    have m : v ∈ (prune g w h p).segments := List.mem_map.mpr
      ⟨i,List.mem_range.mpr (Nat.lt_trans (Nat.lt_succ_self i) ha),rfl⟩
    have q : (prune g w h p).stopped x = false :=
      (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp (live x ok)).1).2
    exact Rat.not_lt.mp fun e => Bool.false_ne_true
      (q.symm.trans (List.any_eq_true.mpr ⟨v,m,(v.dropped _ _).mpr ⟨f,hf,e⟩⟩))

theorem packet (ha : a < (k-1)*Z) (pos : 0 < a) {P : Row → Prop}
    (live : ∀ x, P x → (prune g w h p).erase x = false)
    (single : ∀ x, P x → ∀ y, P y → codeAt g w h a y = codeAt g w h a x → x = y) :
    Bound (dyad (bits k G d hz a)) P (rows g w) (rows g w)
      ((src g w h).questions w ((src g w h).mixed w) true)
      ((base g hz).questions w ((base g hz).mixed w) true) := by
  obtain ⟨rs,r⟩ := stop (hz:=hz) g ha
  have m := ((base g hz).mixed w).pos
  exact script (packet_lock g w h ha) (paid g w h p live ha pos) (i:=gate S a) (rs:=rs)
    r r _ (List.getElem_mem m) (fun x _ hx y _ hy => single x hx y hy)

end EH26.Later
