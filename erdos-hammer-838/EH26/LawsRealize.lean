module

public import EH26.LawsLift
public import EH26.ParamAbsorb
public import EH26.ParamRealize

/-! Reduced boundary. The auxiliary draw census and the partition
into empirical tree classes are produced inside the proof. -/

@[expose] public section
namespace EH26.Laws
open EH25.Opt (cap)

def Construction :=
  ∀ k, 8 ≤ k → ∀ ρ : Rat, 0 < ρ → ρ ≤ 1 →
    ∀ G Z : Nat, 0 < G → 0 < Z →
      ∀ M : Nat, ∃ m ≥ M, 0 < m ∧ ∃ C K D : Nat,
        ∀ d ≥ D, ∀ S : Band.Source k d, G ≤ S.F.q →
          ∃ o : Ordinary S ρ G Z K C, ∀ w : o.s.Sample, Nonempty (o.Finish w m)

end EH26.Laws
