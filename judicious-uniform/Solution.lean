module

public import AnyFrom4
public import Fidelity

@[expose] public section

namespace AllColours

theorem all_colours : Statement := by
  intro r k hr hk
  rcases le_or_gt r 3 with h | h
  · exact small hr h k hk
  exact colour_from_4 (by omega) k hk

theorem bollobas_scott : Goal :=
  fidelity ▸ all_colours

end AllColours
