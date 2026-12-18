module

public import Nikiforov

public section
namespace Nikiforov

/-- Nikiforov, Beyond graph energy, Conjecture 4.48. -/
theorem conjecture448 : Conjecture448 :=
  colorable_reduction (fun hr hn hp hl => Completion.fill hr hn hp hl)

end Nikiforov
