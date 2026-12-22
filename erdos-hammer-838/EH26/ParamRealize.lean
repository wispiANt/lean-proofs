module

public import EH26.ParamWitness

/-! The remaining construction can be stated independently of the
collision tolerance, the sample size and the truncation precision b. -/

@[expose] public section
namespace EH26.Param
open EH25.Opt Extract

def Realizable :=
  ∀ k, 8 ≤ k → ∀ ρ : Rat, 0 < ρ → ρ ≤ 1 →
    ∀ G Z : Nat, 0 < G → 0 < Z → ∃ A : Nat,
      ∀ M : Nat, ∃ m ≥ M, ∃ hm : 0 < m, ∃ C K D : Nat,
        ∀ d ≥ D, ∀ S : Band.Source k d, G ≤ S.F.q → Nonempty (Witness S hm ρ G Z A C K)

end EH26.Param
