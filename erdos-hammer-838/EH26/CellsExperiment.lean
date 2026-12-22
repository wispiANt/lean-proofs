module

public import EH26.CellsSimulation

/-! A single family of prefix laws now yields both the register and
the old experiment used by the passive transfer estimate. -/

@[expose] public section
noncomputable section
namespace EH26.Cells
open Geo.Words.Game Geo.Words.Game.Marker

variable {C : Calendar} {k G m N : Nat} {B W E P Ω : Type} {Z : Scheme C k G}

structure Source (Z : Scheme C k G) (B W E P Ω : Type) (m N : Nat) where
  rules : Menu C k G m
  prior : Nat → Ω → P
  start : P
  empty : ∀ w, prior 0 w = start
  terminal : Ω → Terminal G
  draw : Nat → P → Sampler B W E N
  ordinary : Dist Ω
  known : Nat → Ω → B → W
  possible : ∀ s < C.slots, ∀ w ∈ ordinary.atoms,
    ∀ b ∈ (draw s (prior s w)).bands.atoms, known s w b ∈ (draw s (prior s w)).vectors b

namespace Source
variable (U : Source Z B W E P Ω m N) (a : Nat → Nat) (h : ∀ s, Z.K ≤ a s)

def plan (h : ∀ s, Z.K ≤ a s) : Plan Z P Ω where
  law s p := (U.draw s p).law U.rules
  bits := a
  enough := h
  prior := U.prior
  start := U.start
  empty := U.empty
  terminal := U.terminal

def experiment (h : ∀ s, Z.K ≤ a s) {s : Nat} (hs : s < C.slots) :
    Experiment (U.plan a h).register (U.plan a h).designs B W E (Rule C k G) s N U.rules.rules.length where
  ordinary := U.ordinary
  sim p := (U.draw s p).simulation U.rules ((U.plan a h).law_eq _ _) ((U.plan a h).test_eq hs p)
  known := U.known s
  possible := U.possible s hs

theorem old_bound {s : Nat} (hs : s < C.slots) :
    (U.experiment a h hs).old C.slots ≤
      (U.rules.rules.length:Rat)*(N:Rat)*precision (a s) :=
  (U.experiment a h hs).old_bound (U.plan a h).thin hs Rat.natCast_nonneg Rat.natCast_nonneg
    (fun p => by rw [(U.plan a h).error]; exact Rat.le_refl)

end Source
end EH26.Cells
