module

public import EH26.PruningGate

/-! The old tree conditioned on an entrance and its band key may be
used to sample the exterior readings independently of the remaining
ordinary trajectory. The score reads just the set of these triangles. -/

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

def deviation (a : Nat) (y : Key) (f : Observe.Trace → Rat) (x : Row) :=
  if index g w a x.2 x.1.1 = y then f x.1.1 + -1*
    (conditioned (coupled g w) (key g w a) y).mean (fun z => f z.2.1.1) else 0

theorem balance (ha : a < (k-1)*Z) {y : Key} (hy : live g hz a y.1 y.2.1)
    {x : Row} (hx : x ∈ ((base g hz).mixed w).ys) (f : Observe.Trace → Rat) :
    (empirical (Laws.pool (ts g w a) ((base g hz).mixed w).ys x)
      (pool_pos _ hx)).mean (deviation g w a y f) ≤ 0 := by
  let s := base g hz
  let E := empirical (Laws.pool (ts g w a) (s.mixed w).ys x) (pool_pos _ hx)
  have u (z) (hz' : Occurs E z) : z.2 = x.2 := by
    have m := path_mem [] _ _ hz'
    obtain ⟨v,t⟩ := List.mem_filter.mp m
    exact ((last_key _ w (stop g ha) hx v).mp t).1
  by_cases hb : x.2 = y.2.1
  · have j : E.mean (deviation g w a y f) = E.mean (fun z => residual g w a y f z.1.1) := by
      apply congr_mean
      intro z hz'
      unfold deviation residual
      rw [u z hz',hb]
    change E.mean _ ≤ _
    rw [j]
    have b : Occurs s.L x.1.1 := (w.support _ ((s.mixed w).valid _ hx).1).1
    apply Rat.le_of_mul_le_mul_left _ (Dense.visible_pos (gate S a) x.2 b)
    rw [Dense.Early.conditional (stop g ha) hx (residual g w a y f),
      centered g w ha hy hx hb,Rat.mul_zero]
    exact Rat.le_refl
  rw [← E.constant 0]
  apply Registers.mono
  intro z hz'
  have q : index g w a z.2 z.1.1 ≠ y :=
    fun m => hb ((u z hz').symm.trans (congrArg (fun k : Key => k.2.1) m))
  rw [deviation,if_neg q]
  exact Rat.le_refl

variable (F : Cells.Pool → Observe.Trace → Rat)
    (sets : ∀ l m, (∀ U, U ∈ l ↔ U ∈ m) → F l = F m)

include sets in
theorem expose (ha : a < (k-1)*Z) {y : Key} (hy : live g hz a y.1 y.2.1) :
    (coupled g w).mean (fun z => deviation g w a y (F (pool g hz a z.1)) z.2) ≤ 0 := by
  let f (T : Law Row) (x : Row) := deviation g w a y (F (peeled g w a T x)) x
  have j : (coupled g w).mean (fun z => deviation g w a y (F (pool g hz a z.1)) z.2) =
      Dense.weighted (old g w) f := by
    rw [coupled,joint (old g w).trees (fun T => deviation g w a y (F (pool g hz a T)))]
    apply congr_mean
    intro T ht
    apply congr_mean
    intro x hx
    unfold f
    rw [sets _ _ (accessible g w ha ht hx)]
  rw [j]
  obtain ⟨us,q⟩ := Dense.Early.part w (stop g ha)
  unfold old Source.tree
  rw [q]
  apply Dense.expose
  constructor
  · intro x _ T _ M _ e
    unfold f
    rw [sets _ _ (ext_past g w (a:=a) (x:=x) e)]
  intro x hx T _
  apply Rat.le_trans _ (balance g w ha hy hx (F (peeled g w a T x)))
  apply Registers.mono
  intro z hz'
  have m := path_mem [] _ _ hz'
  obtain ⟨b,e⟩ := List.mem_filter.mp m
  unfold f
  rw [sets _ _ (own_past g w (T:=T) ha hx b e)]
  exact Rat.le_refl

end EH26.Packets
