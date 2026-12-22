module

public import EH26.SlackReady

/-! Direct route from real plans plus marker and pruning data on
cheap levels to the geometric lifting input of the joint estimate. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}

open EH25.Opt (cap)
open Laws.Clock (threshold)
variable {C K G Z m : Nat} {ρ δ : Rat}

def Complete (S : Band.Source k d) (ρ δ : Rat) (G Z K C m : Nat) :=
  ∃ real : RealPlans S.F C, ∃ tape : Laws.Source.Tape Observe.Trace k d K ((k-1)*Z),
    ∀ hk : 8 ≤ k, ∀ hz : 0 < Z, ∀ p : 0 < ρ, ∀ hg : 0 < G, ∀ fit : G ≤ S.F.q,
      let g := provider real ((k-1)*Z)
      ∀ h : Slots.SideBudget S g (threshold S hz) ((k-1)*Z),
        FinalSteps (Slots.ordinary S g tape hk hz p hg fit h) δ m

theorem finish (k Z : Nat) : Param.Eventually fun d =>
    ∀ S : Band.Source k d, ∀ (ρ δ : Rat) (G K C m : Nat),
    8 ≤ k → 0 < Z → 0 < ρ → 0 < G → G ≤ S.F.q → Complete S ρ δ G Z K C m →
      ∃ W : Nat, ∃ o : Laws.Ordinary S ρ G Z K W,
        ∃ w : o.s.Sample, ∃ f : o.Finish w m,
          o.s.L.mean (fun x => (o.a.g x:Rat)) ≤
            10*Param.gain (cap k) (budget k C ((k-1)*Z)+2) o.s.F.q d + 2 ∧
          f.tests.path.budget + f.tests.discard.budget ≤ δ := by
  apply (Noise.Twin.both k ((k-1)*Z)).map
  rintro d h S ρ δ G K C m hk hz p hg fit ⟨real,l,e⟩
  let g := provider real ((k-1)*Z)
  obtain ⟨side,q⟩ := h S _ g (threshold S hz) (Nat.le_add_left ..)
  let o := Slots.ordinary S g l hk hz p hg fit side
  apply close (o:=o) _ (e hk hz p hg fit side)
  exact q (Slots.labels S g _ l)

/-- Only one census is needed. Its bookkeeping constant may depend
on d. The real estimate and the tape format remain uniform. -/
def Inputs := Joint.CheapLevels fun k z => Joint.Choices k fun ρ G Z =>
  ∀ δ : Rat, 0 < δ → ∀ M : Nat, ∃ C K : Nat, ∀ D : Nat, ∃ d ≥ D, Geo.scale (2^d) ≤ z ∧
    ∃ S : Band.Source k d, ∃ m ≥ M, Complete S ρ δ G Z K C m

theorem flexible (h : Inputs) : Joint.Flexible := by
  intro k hk z c low b n pb pn
  obtain ⟨ρ,e,G,Z,p,u,r,t,s⟩ := h k hk z c low b n pb pn
  refine ⟨ρ,e,G,Z,p,u,r,t,?_⟩
  intro δ pd M
  obtain ⟨C,K,f⟩ := s δ pd M
  obtain ⟨E,ready⟩ := finish k Z
  obtain ⟨B,fit⟩ := Param.source_large k G
  refine ⟨budget k C ((k-1)*Z)+2,K,?_⟩
  intro D
  obtain ⟨d,hd,cost,S,m,l,w⟩ := f (D+E+B)
  exact ⟨d,by omega,cost,S,m,l,ready d (by omega) S ρ δ G K C m
    (by omega) t.slots p t.groups (fit d (by omega) S) w⟩

theorem lift (h : Inputs) : Joint.Lift := Joint.flexible_lift (flexible h)

end EH26.Slack
