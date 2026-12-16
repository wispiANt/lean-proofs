module
public import FK.MaskFast
public import FK.FiniteData10
public import FK.FiniteData11
public import FK.FiniteData12
public import FK.FiniteData13
public import FK.FiniteData14
public import FK.FiniteData15
public import FK.FiniteData16
public import FK.FiniteData17
public import FK.FiniteData19

@[expose] public section
namespace FK.Finite

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

theorem masks10 : ∀ t < 10, ∀ d ≤ 3, masks 10 3 t d = mask10 t d :=
  verify_masks (by decide +kernel)

theorem masks11 : ∀ t < 11, ∀ d ≤ 3, masks 11 3 t d = mask11 t d :=
  verify_masks (by decide +kernel)

theorem masks12 : ∀ t < 12, ∀ d ≤ 3, masks 12 3 t d = mask12 t d :=
  verify_masks (by decide +kernel)

theorem masks13 : ∀ t < 13, ∀ d ≤ 4, masks 13 4 t d = mask13 t d :=
  verify_masks (by decide +kernel)

theorem masks14 : ∀ t < 14, ∀ d ≤ 4, masks 14 4 t d = mask14 t d :=
  verify_masks (by decide +kernel)

theorem masks15 : ∀ t < 15, ∀ d ≤ 4, masks 15 4 t d = mask15 t d :=
  verify_masks (by decide +kernel)

theorem masks16 : ∀ t < 16, ∀ d ≤ 5, masks 16 5 t d = mask16 t d :=
  verify_masks (by decide +kernel)

theorem masks17 : ∀ t < 17, ∀ d ≤ 5, masks 17 5 t d = mask17 t d :=
  verify_masks (by decide +kernel)

theorem masks19 : ∀ t < 19, ∀ d ≤ 6, masks 19 6 t d = mask19 t d :=
  verify_masks (by decide +kernel)

end FK.Finite
