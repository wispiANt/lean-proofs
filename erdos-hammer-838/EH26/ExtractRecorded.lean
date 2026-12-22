module

public import EH26.ExtractRates
public import EH26.MarkerRegistered

/-! Assemble one class directly from the end-of-slot observations
of the marker construction and an empirical tree ledger. -/

@[expose] public section
namespace EH26.Extract
open EH25.Opt Geo.Words.Game Geo.Words.Game.Marker

structure Recorded (k : Nat) where
  T : Type
  X : Type
  D : Type
  A : Type
  Ω : Type
  S : System D
  R : Marker.Register A Ω S
  i : Nat
  H : Schedule k
  hn : 0 < H.slots
  L : Ledger T X
  keep : T → Bool
  block : T → Blocks H
  law : T → Nat → Rat
  valid : ∀ t, keep t → Law (letters k) (law t)
  support : ∀ t, keep t →
    ((letters k).all fun j => decide (j < (block t).last) || decide (law t j = 0)) = true
  observed : ∀ t, keep t → ∃ F rep menu, Registered R i (block t) F rep menu
  names : ∀ t, keep t → (block t).group = L.group t
  slots : ∀ t, keep t → ∀ s ∈ (block t).copy.slots H.clock, s ∈ L.slots t
  scale : Rat
  positive : 0 < scale
  small : scale ≤ 1

namespace Recorded
variable {k m : Nat} (r : Recorded k)

noncomputable def population (hm : 0 < m) (a : r.L.Settings m) : Population k where
  T := r.T
  X := r.X
  D := r.D
  c := r.L.calibrated hm a
  C := r.H.clock
  S := r.S
  d := r.R.piece 0 r.R.start r.i
  keep := r.keep
  copy t := (r.block t).copy
  law := r.law
  valid t ht := ⟨(r.block t).enumerated,r.valid t ht,r.support t ht⟩
  retained t ht := by
    obtain ⟨F,rep,menu,ok⟩ := r.observed t ht
    exact ok.retained r.hn
  group := r.names
  slots t ht s u := r.slots t ht s (Blocks.slot_exact.mpr u)
  scale := r.scale
  nonneg := Rat.le_of_lt r.positive
  small := r.small

noncomputable def register {n d : Nat} {ε : Rat} (hk : 8 ≤ k) (hm : 0 < m)
    (a : r.L.Settings m) (b : Bands (r.population hm a) d)
    {history : History (r.population hm a) m} (c : Clock history)
    (clock : r.L.clock = List.range c.windows.stop)
    (pre : ∀ s ∈ r.L.clock, ∀ t, c.H s t =
      Log.H (r.L.rows t) (r.L.slot s).as (r.L.history s t) m)
    (post : ∀ s ∈ r.L.clock, ∀ t, c.H (s+1) t =
      Log.H (r.L.rows t) (r.L.slot s).bs (r.L.branch s t) m)
    (e : Rat) (error : ∀ s ∈ r.L.clock, (r.L.slot s).error m ≤ e)
    (tol : ε ≤ c.windows.width)
    (rare : 2*(n:Rat)*n*((r.L.width:Rat)*(r.L.base e + r.L.slope r.scale*(2*c.windows.width))) ≤ 1) :
    EH26.Extract.Register k n m d ε := by
  refine c.register hk b (r.L.base e) (r.L.slope r.scale) tol ?_ ?_ rare
  · exact EH25.Geo.div_nn Rat.natCast_nonneg
      (Rat.mul_pos (Rat.natCast_pos.mpr r.L.positive) r.positive)
  · have mem := a.inside
    refine ⟨a.peak,clock ▸ mem,?_⟩
    have eq : load (r.population hm a) c.H a.peak = r.L.normLoad m r.scale a.peak :=
      c.slot_load (s:=a.peak) (r.L.slot a.peak) (pre _ mem) (post _ mem)
    rw [eq]
    exact r.L.calibrate r.positive a.fits (error _ mem)

end Recorded
end EH26.Extract
