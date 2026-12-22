module

public import EH26.AnalyticPassive
public import EH26.PruningCheap

/-! A local comparison on explicit finite laws suffices for the lift.
There is no assumed rate in this final premise. -/

@[expose] public section
noncomputable section
namespace EH26.Packets
open Erdos838.Core Erdos838.Extraction Registers Laws Laws.Source

def Transfer := ∀ k, 100 ≤ k → ∀ ρ : Rat, ∀ p : 0 < ρ, ρ ≤ 1 →
  ∀ G Z : Nat, 0 < G → ∀ hz : 0 < Z, ∃ J, Param.Eventually fun d =>
    ∀ S : Band.Source k d, G ≤ S.F.q →
      let g := Analytic.paired S.F Z
      ∃ w : (base g hz).Sample, ∀ h : Ready k G d hz, Compared g w h p J

theorem local_bound (m : Transfer) : Analytic.Local := by
  intro k hk ρ p u G Z hg hz ε pos
  obtain ⟨J,f⟩ := m k hk ρ p u G Z hg hz
  refine ⟨(system k G hz).K,?_⟩
  apply (f.and (cheap k G J hg hz p pos)).map
  intro d e S ok
  let g := Analytic.paired S.F Z
  obtain ⟨w,t⟩ := e.1 S ok
  obtain ⟨h,b⟩ := e.2
  exact ⟨blueprint g w h,rfl,w,busy g hz,b S _ g w (t h)⟩

theorem lift (m : Transfer) : Joint.Lift :=
  Analytic.lift (Analytic.of_local (local_bound m))

end EH26.Packets
