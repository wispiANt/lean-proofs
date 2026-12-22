module

public import EH26.MarkerStrings

/-! The finite transfer bound for a passive witness. The exponents
use only the register sizes strictly before s. The designated path
may continue beyond this entrance to determine its actual piece. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open Erdos838.Core EH25.Geo

variable {D P Ω A B W E I X Y : Type} {S : System D} {R : Register P Ω S}
    {F : ∀ s, P → Design A S s} {n s : Nat} {N M ε : Rat}

structure Experiment (R : Register P Ω S) (F : ∀ s, P → Design A S s)
    (B W E I : Type) (s : Nat) (N M : Rat) where
  ordinary : Dist Ω
  sim : ∀ p, Simulation B W E I (F s p) N M
  known : Ω → B → W
  possible : ∀ w ∈ ordinary.atoms, ∀ b ∈ (sim (R.prior s w)).bands.atoms,
    known w b ∈ ((sim (R.prior s w)).cells b).atoms

namespace Experiment
variable (T : Experiment R F B W E I s N M)

/-- Probability of some eligible list failing constancy, averaging
first over the band and earlier records at fixed ordinary trajectory. -/
noncomputable def old (n : Nat) := T.ordinary.mean fun w =>
  (T.sim (R.prior s w)).actual (R.datum n s w) (T.known w)

theorem old_bound (thin : Design.Thin F R) (hs : s < n) (hn : 0 ≤ N) (hm : 0 ≤ M)
    (small : ∀ p, (F s p).error ≤ ε) : T.old n ≤ M*N*ε := by
  rw [old,← T.ordinary.constant (M*N*ε)]
  apply T.ordinary.mono
  intro w hw
  exact Rat.le_trans ((T.sim _).compare _ hn hm _ (T.possible _ hw))
    (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (thin.rare n s hs w) (small _))
      (Rat.mul_nonneg hm hn))

end Experiment

end EH26.Geo.Words.Game.Marker
