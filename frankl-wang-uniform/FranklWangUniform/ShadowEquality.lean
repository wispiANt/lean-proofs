module

public import FranklWangUniform.Lifting
public import PaperLib.Combinatorics.SetFamily.LovaszShadow

@[expose] public section

namespace FranklWangUniform

/-- Reuse the integer equality case from the Kneser–Grundy project. -/
theorem fullLayerShadowEquality : FullLayerShadowEquality := by
  intro n d m F hd hdm _ hu hc hs
  exact Finset.exists_eq_powersetCard_of_card_shadow_eq (by omega) hdm
    (fun _ hA => mem_layer.mp (hu hA)) hc hs

end FranklWangUniform
