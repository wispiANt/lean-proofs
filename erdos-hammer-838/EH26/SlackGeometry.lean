module

public import EH26.SlackDrawing

/-! A geometric sufficient condition with explicit probabilities of
bad paths and rejected trees. The real plans and the loss estimate
are for one common frame at arbitrarily large cheap levels. -/

@[expose] public section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Registers Laws Laws.Source Joint
open EH26.Dense (Blueprint)

def Geometry := CheapLevels fun k z => Choices k fun ρ G Z =>
  ∀ p : 0 < ρ, ∀ hz : 0 < Z, ∀ ε : Rat, 0 < ε →
    ∃ C K : Nat, ∀ D : Nat, ∃ d ≥ D, Geo.scale (2^d) ≤ z ∧
      ∃ S : Band.Source k d, ∃ r : RealPlans S.F C,
        let g := provider r ((k-1)*Z)
        ∃ V : Blueprint S G hz, V.U.K = K ∧ ∃ w : (V.pairedRun g).Sample,
          ∃ bad : Grid Observe.Trace → Bool, V.pairedLoss g p w bad ≤ ε

theorem inputs (h : Geometry) : Inputs := by
  intro k hk z cheap above b n pb pn
  obtain ⟨ρ,e,G,Z,p,u,r,t,s⟩ := h k hk z cheap above b n pb pn
  refine ⟨ρ,e,G,Z,p,u,r,t,?_⟩
  intro δ small M
  obtain ⟨C,K,f⟩ := s p t.slots (δ/2) (Param.quotient_pos small (by decide))
  obtain ⟨E,a⟩ := Blueprint.pairedAttempt (by omega : 8 ≤ k) p t.groups t.slots C small
  refine ⟨C,K,?_⟩
  intro D
  obtain ⟨d,hd,cost,S,g,V,rfl,w,bad,l⟩ := f (D+E)
  exact ⟨d,by omega,cost,S,M,Nat.le_refl _,a d (by omega) S g V w bad l M⟩

theorem geometric_lift (h : Geometry) : Joint.Lift := lift (inputs h)

end EH26.Slack
