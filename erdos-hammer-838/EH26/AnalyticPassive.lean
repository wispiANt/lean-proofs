module

public import EH26.AnalyticUniform
public import EH26.PruningResult

/-! A single paired provider for every source. The remaining passive
test only asks for the simulation law and one inexpensive census. -/

@[expose] public section
noncomputable section
namespace EH26.Analytic
open Erdos838.Core Erdos838.Extraction Registers Laws Laws.Source
open EH26.Dense (Blueprint)
variable {k d Z G : Nat} {ρ : Rat}

def allowance (k : Nat) := (uniform k).choose

theorem planFor (F : Band.Frame k d) : Slack.RealPlans F (allowance k) :=
  (uniform k).choose_spec d F

def paired (F : Band.Frame k d) (Z : Nat) :=
  Slack.provider (planFor F) ((k-1)*Z)

def Affordable (S : Band.Source k d) (G : Nat) (hz : 0 < Z) (p : 0 < ρ) (K : Nat) (ε : Rat) :=
  let g := paired S.F Z
  ∃ V : Blueprint S G hz, V.U.K = K ∧ ∃ w : (V.pairedRun g).Sample,
    ∃ extra : Grid Observe.Trace → Bool, V.passiveLoss g p w extra ≤ ε

def Passive := Joint.CheapLevels fun k z => Joint.Choices k fun ρ G Z =>
  ∀ p : 0 < ρ, ∀ hz : 0 < Z, ∀ ε : Rat, 0 < ε →
    ∃ K : Nat, ∀ D : Nat, ∃ d ≥ D, Geo.scale (2^d) ≤ z ∧
      ∃ S : Band.Source k d, Affordable S G hz p K ε

theorem passive (h : Passive) : Slack.Passive := by
  intro k hk z cheap above b n pb pn
  obtain ⟨ρ,e,G,Z,p,u,r,t,s⟩ := h k hk z cheap above b n pb pn
  refine ⟨ρ,e,G,Z,p,u,r,t,?_⟩
  intro pos hz ε small
  obtain ⟨K,f⟩ := s pos hz ε small
  refine ⟨allowance k,K,?_⟩
  intro D
  obtain ⟨d,hd,cost,S,h⟩ := f D
  exact ⟨d,hd,cost,S,planFor S.F,h⟩

theorem inputs (h : Passive) : Slack.Inputs := Slack.passive_inputs (passive h)

theorem lift (h : Passive) : Joint.Lift := Slack.passive_lift (passive h)

/-- A sufficient local estimate for arbitrary large sources. The
parameter choices and the restriction to cheap levels are automatic. -/
def Local := ∀ k, 100 ≤ k → ∀ ρ : Rat, ∀ p : 0 < ρ, ρ ≤ 1 →
  ∀ G Z : Nat, 0 < G → ∀ hz : 0 < Z, ∀ ε : Rat, 0 < ε →
    ∃ K, Param.Eventually fun d => ∀ S : Band.Source k d, G ≤ S.F.q →
      Affordable S G hz p K ε

theorem of_local (h : Local) : Passive := by
  intro k hk z _ above
  apply Joint.choices (by omega)
  intro ρ _ u G Z g _ p hz ε small
  obtain ⟨K,E,f⟩ := h k hk ρ p u G Z g hz ε small
  refine ⟨K,?_⟩
  intro D
  obtain ⟨d,hd,cost,S,fit⟩ := Joint.cheap_source (k:=k) (G:=G) above (D+E)
  exact ⟨d,by omega,cost,S,f d (by omega) S fit⟩

end EH26.Analytic
