module

public import EH26.Describe61
public import EH26.Symbols60

/-! Signed coordinates for singleton size steps. Each chosen
increment row is split at the endpoint dictated by its growth direction.
The signs are chosen only once, at an interior sample. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Basis64
open Std Lean.Grind Sweep Sweep.Flags Linear Group54 Group58 Describe60 Describe61
open Trajectory Joint55
open scoped Classical
variable {G A B : Type} [IntModule G] [LT G] [LE G] [LawfulOrderLT G]
    [IsLinearOrder G] [OrderedAdd G] {g : G} {X : List G}

/-- Integer multiples in the singleton layer have their expected value. -/
theorem read_int (div : Divisible G) (hg : 0 < g) (m : Int) :
    (single hg).read div (fun _ => (m : Rat)) = m • g := by
  apply (Layer.graph _ _ _).unique _ stable_rat (single hg).signs
  refine ⟨1,by decide,[m],?_,?_⟩
  · funext j i
    simp [single,Pivot54.combine,Linear.dot,one,mul,Flags.times,Describe61.lift,
      Ring.zsmul_eq_intCast_mul,AddCommMonoid.add_zero]
  · simp [single,Linear.dot,NatModule.one_nsmul,AddCommMonoid.add_zero]

end EH26.Frame.Basis64
