module

public import EH26.PruningReduce

/-! Sufficient passive-test input to the paired extraction.
Missing readings, side payments, sampling, all rare prefixes and all
line and edge rejections are already accounted for. -/

@[expose] public section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Registers Laws Laws.Source Joint
open EH26.Dense (Blueprint)

def Passive := CheapLevels fun k z => Choices k fun ρ G Z =>
  ∀ p : 0 < ρ, ∀ hz : 0 < Z, ∀ ε : Rat, 0 < ε →
    ∃ C K : Nat, ∀ D : Nat, ∃ d ≥ D, Geo.scale (2^d) ≤ z ∧
      ∃ S : Band.Source k d, ∃ r : RealPlans S.F C,
        let g := provider r ((k-1)*Z)
        ∃ V : Blueprint S G hz, V.U.K = K ∧ ∃ w : (V.pairedRun g).Sample,
          ∃ extra : Grid Observe.Trace → Bool, V.passiveLoss g p w extra ≤ ε

theorem geometry (h : Passive) : Geometry := by
  intro k hk z cheap above b n pb pn
  obtain ⟨ρ,e,G,Z,p,u,r,t,s⟩ := h k hk z cheap above b n pb pn
  refine ⟨ρ,e,G,Z,p,u,r,t,?_⟩
  intro pos hz ε small
  obtain ⟨C,K,f⟩ := s pos hz (ε/5) (Param.quotient_pos small (by decide))
  obtain ⟨E,a⟩ := Blueprint.paired_reduced (by omega : 8 ≤ k) hz pos C small
  refine ⟨C,K,?_⟩
  intro D
  obtain ⟨d,hd,cost,S,g,V,j,w,bad,l⟩ := f (D+E)
  exact ⟨d,by omega,cost,S,g,V,j,w,V.guard _ bad,a d (by omega) S G g V w bad l⟩

theorem passive_inputs (h : Passive) : Inputs := inputs (geometry h)

theorem passive_lift (h : Passive) : Joint.Lift := lift (passive_inputs h)

end EH26.Slack
