module

public import EH26.MarkerGroups
public import EH26.MarkerPowers

/-! Derive the representative and nesting hypotheses from the
posterior observations. Earlier observed cells constrain the entire
later support, including every possible later marker vertex. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open Erdos838.Geometry EH25.Geo.Separation

structure Reading where
  light : List Point
  weight : Point → Rat
  size : Nat
  loss : Rat
  error : Rat
  obs : Observation light weight size loss error

namespace Terminal
variable {k g : Nat} {H : Schedule k}
    (B : Blocks H) (Y : Nat → Terminal g) (obs : Nat → Nat → Face)

def cells : Cells :=
  ⟨fun x => (Y x).point,fun x => (Y x).band B.group,fun x => (Y x).gap B.group,obs⟩

/-- The supplied group lists are the incident slopes at each
representative. Only the sampled group's incidence is required. -/
structure Posterior (read : Nat → Nat → Reading) (group : Nat → Nat → List Rat)
    (bad : List Rat) : Prop where
  valid : B.group < g
  fit : ∀ x ≤ B.last, ∀ i < g, Fits bad (group x i) ((Y x).band i)
  order : ∀ x y, x < y → y ≤ B.last → (Y x).point.x < (Y y).point.x
  edges : ∀ x y, x < y → y ≤ B.last →
    slope (Y x).point (Y y).point ∈ group x B.group ∧
    slope (Y x).point (Y y).point ∈ group y B.group
  signs : ∀ x y z, x < y → y < z → z ≤ B.last →
    Turns (dir (B.sign x y z)) (slope (Y x).point (Y y).point)
      (slope (Y y).point (Y z).point)
  seen : ∀ x ≤ B.last, ∀ s < H.slots,
    (read s x).obs.see (Y x).point = some (obs s (B.block (s+1) x))
  past : ∀ x ≤ B.last, ∀ s t, s < t → t < H.slots → ∀ p ∈ (read t x).light,
    (read s x).obs.see p = some (obs s (B.block (s+1) x))

variable {B Y obs} {read : Nat → Nat → Reading} {group : Nat → Nat → List Rat}
    {bad : List Rat}

theorem Posterior.labels (h : Posterior B Y obs read group bad) :
    (cells B Y obs).Labels B := by
  refine ⟨h.order,?_,h.signs,?_,?_⟩
  · intro x y xy hy
    have hx := Nat.le_trans (Nat.le_of_lt xy) hy
    obtain ⟨a,b⟩ := h.edges x y xy hy
    exact ⟨(h.fit x hx _ h.valid).2.2.2 _ a,(h.fit y hy _ h.valid).2.2.2 _ b⟩
  · intro x hx s hs
    exact ((read s x).obs.support _ _ (h.seen x hx s hs)).2.1
  · intro x hx s t st ht p hp
    have sub := ((read t x).obs.support _ _ (h.seen x hx t ht)).2.2 p hp
    exact ((read s x).obs.support _ _ (h.past x hx s t st ht p sub)).2.1

end Terminal

end EH26.Geo.Words.Game.Marker
