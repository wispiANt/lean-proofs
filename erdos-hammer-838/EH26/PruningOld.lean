module

public import EH26.PruningReplacement

/-! The earlier-marker constancy bound for the actual old
tree with one path sampled by mass. -/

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


theorem mixture_mem {X Y : Type} (D : Dist X) (f : X → Dist Y) {u : Y}
    (h : u ∈ (Cells.Mixture.combine D f).atoms) :
    ∃ x ∈ D.atoms, u ∈ (f x).atoms :=
  List.mem_flatMap.mp (((Render.distinct _).2 _).mp h)

theorem in_support {X : Type} {L : Law X} {x : X} (m : x ∈ (convert L).atoms) : Occurs L x := by
  obtain ⟨⟨y,r⟩,h,e⟩ := mixture_mem _ _ m
  have t : x = y := List.mem_singleton.mp e
  exact ⟨r,t.symm ▸ h⟩

theorem drawn {y : Key} {z : Outcome} (m : z ∈ (conditioned (coupled g w) (key g w a) y).atoms) :
    Occurs (old g w).trees z.1 := by
  have u : z ∈ (coupled g w).atoms := by unfold conditioned at m; split at m <;> exact m
  obtain ⟨T,t,p⟩ := mixture_mem _ _ u
  obtain ⟨x,_,q⟩ := mixture_mem _ _ p
  have r : z = (T,x) := List.mem_singleton.mp q
  rw [r]; exact in_support t

def auxiliary (a : Nat) (x : Observe.Trace) (b : Nat) :=
  let D := sampler g w a (prior d a x)
  let v := known g w a x b
  (D.histories b v).mean fun z =>
    flagOf (∃ f ∈ D.menu (menu k G hz) (system k G hz).tower a b v z,
      Varies ((system k G hz).tower.system G) a
        ((blueprint g w h).pairedPlan.register.datum ((k-1)*Z) a x) f)

theorem auxiliary_eq (ha : a < (k-1)*Z) :
    (coupled g w).mean (fun z => auxiliary g w h a z.2.1.1 z.2.2) = reference g w h ha := by
  rw [marginal g w (auxiliary g w h a)]
  exact (convert_mean (base g hz).L
    (fun x => (bands S.F.q S.F.many).mean (auxiliary g w h a x))).symm

theorem pays (ha : a < (k-1)*Z) (z : Outcome) :
    redraw g w h a z ≤ auxiliary g w h a z.2.1.1 z.2.2 := by
  let D := sampler g w a (prior d a z.2.1.1)
  let b := z.2.2
  let v := known g w a z.2.1.1 b
  unfold redraw auxiliary
  split
  · rename_i e
    apply Dist.mono
    intro u hu
    apply flag_sub
    rintro ⟨A,M,cov,m⟩
    have ht := drawn g w hu
    have n := pool_size g (hz:=hz) ((base g hz).few w _ _ _ ht) ha
    obtain ⟨r,hr,q⟩ := (menu k G hz).covers _ n A M cov
    refine ⟨_,?_,m⟩
    have ok : D.enabled b = true := e
    change _ ∈ D.menu (menu k G hz) (system k G hz).tower a b v u
    rw [Cells.Sampler.menu,if_pos ok]
    exact List.mem_map.mpr ⟨r,hr,q _ _⟩
  exact Dist.nn _ (fun _ _ => flag_nn _)

def oldRisk (a : Nat) := Dense.weighted (old g w) fun T x => hit g w h a (T,x)

theorem earlier_bound (ha : a < (k-1)*Z) : oldRisk g w h a ≤ reference g w h ha := by
  have e : oldRisk g w h a = (coupled g w).mean (hit g w h a) :=
    (joint _ (fun T x => hit g w h a (T,x))).symm
  rw [e,← auxiliary_eq]
  exact Rat.le_trans (resample g w h ha) (Dist.mono _ fun z _ => pays g w h ha z)

end EH26.Packets
