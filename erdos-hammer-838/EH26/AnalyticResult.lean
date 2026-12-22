module

public import EH26.AnalyticPlans
public import EH26.LayoutTransport

/-! Uniform strict real plans and the rational paired provider for
all sufficiently large levels, for every frame of those parameters. -/

@[expose] public section
namespace EH26.Analytic
open Band Slack

theorem displacements {k d : Nat} (F : Frame k d) : Displacements F (C0 k) := by
  intro P t i T B light ht fine hi
  exact Construction.transport B light ht (Param.wide d) fine hi

theorem eventualPlans (k : Nat) :
    Param.Eventually fun d => ∀ F : Frame k d, RealPlans F (fee k) := by
  apply (plans k (C0 k)).map
  intro d h F
  exact h F (displacements F)

theorem eventualProvider (k : Nat) :
    Param.Eventually fun d => ∀ F : Frame k d,
      Nonempty (Provider F (Param.flagBudget k (fee k))) := by
  apply (eventualPlans k).map
  intro d h F
  exact supply (h F)

end EH26.Analytic
