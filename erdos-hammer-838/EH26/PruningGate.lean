module

public import EH26.PruningPeel

/-! Enriched entrance posteriors at a fixed earlier-cell key. -/

@[expose] public section
noncomputable section
namespace EH26.Packets
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Laws Laws.Source EH25.Geo
open EH25.Opt (cap)
open Cells.Grid (vectors largest)
open Slack.Slots
open Observe (beginAt)
open scoped Classical
variable {k d C G Z i a b : Nat} {S : Band.Source k d} {hz : 0 < Z}
    {ρ : Rat} (g : Slack.Provider S.F C)
open Geo.Words.Game Geo.Words.Game.Marker
variable (w : (base g hz).Sample)
variable (h : Ready k G d hz) (p : 0 < ρ)
open Dense (charge Layout Album)
open Cells.Scale (dyad cost width bits)
open Registers.Process
open Dense.Early (pre End last_key)
open Dense (visible)
attribute [local instance] key_decidable

theorem recover_gate {x y : Observe.Trace} (ha : a < (k-1)*Z)
    (hx : Occurs (base g hz).L x) (hy : Occurs (base g hz).L y)
    (e : prior d a x = prior d a y) (hb : live g hz a (prior d a x) b)
    (v : known g w a x b = known g w a y b) :
    visible (base g hz) (gate S a) b x = visible (base g hz) (gate S a) b y := by
  have by' : live g hz a (prior d a y) b := e ▸ hb
  simp only [known,value,Prod.mk.injEq,
    Nat.mod_eq_of_lt (within g w x hx hb (by decide : 0 < 2)),
    Nat.mod_eq_of_lt (within g w x hx hb (by decide : 1 < 2)),
    Nat.mod_eq_of_lt (within g w y hy by' (by decide : 0 < 2)),
    Nat.mod_eq_of_lt (within g w y hy by' (by decide : 1 < 2))] at v
  have u : (base g hz).hist (gate S a) x = (base g hz).hist (gate S a) y := by
    apply ((M S g (Clock.threshold S hz)).agreement _ _ (i:=gate S a) hx hy).mpr
    rw [gate,Nat.mul_div_cancel _ S.F.many]; exact e
  have t : (run g w).token (gate S a) b x = (run g w).token (gate S a) b y :=
    Prod.ext rfl (Prod.ext v.1 v.2)
  exact Noise.Run.decode (R:=run g w) (gate_time g ha) hx hy u t

def residual (a : Nat) (y : Key) (f : Observe.Trace → Rat) (x : Observe.Trace) :=
  if index g w a y.2.1 x = y then f x + -1*
    (conditioned (coupled g w) (key g w a) y).mean (fun z => f z.2.1.1) else 0

theorem centered (ha : a < (k-1)*Z) {y : Key} (hy : live g hz a y.1 y.2.1)
    {x : Row} (hx : x ∈ ((base g hz).mixed w).ys) (hb : x.2 = y.2.1)
    (f : Observe.Trace → Rat) :
    Dense.restricted (base g hz) (gate S a) x.2 x.1.1 (residual g w a y f) = 0 := by
  let s := base g hz
  let view := visible s (gate S a) x.2
  by_cases hit : ∃ z, Occurs s.L z ∧ view z = view x.1.1 ∧ index g w a y.2.1 z = y
  · obtain ⟨z,hz',ez,r⟩ := hit
    have l : y.2.1 < S.F.q := by rw [← hb]; exact ((base g hz).mixed w).valid _ hx |>.2
    have u := center g w (a:=a) l f
    apply Eq.trans _ u
    apply congr_mean
    intro t ht
    change (if view t = view x.1.1 then residual g w a y f t else 0) = residual g w a y f t
    by_cases m : index g w a y.2.1 t = y
    · have v := m.trans r.symm
      have p : prior d a t = y.1 := congrArg Prod.fst m
      have q := recover_gate g w ha ht hz' (congrArg Prod.fst v)
        (b:=y.2.1) (by rw [p]; exact hy) (congrArg (fun z : Key => z.2.2) v)
      have j : view t = view z := by unfold view; rw [hb]; exact q
      rw [if_pos (j.trans ez)]
    rw [residual,if_neg m,ite_self]
  rw [← (base g hz).L.constant 0]
  apply congr_mean
  intro t ht
  split
  · rename_i e
    exact if_neg (fun q => hit ⟨t,ht,e,q⟩)
  rfl

end EH26.Packets
