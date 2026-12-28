module

public import FastPrice
public import SharedQuote

@[expose] public section

open TwoColours TwoColours.Reduced

namespace AllColours.PricePilot.PriceTree

/-- Reuse the fast fixed-point check. Its conclusion is the original
    exact tree test, with all five fields copied without modification. -/
def packed (t : PriceTree) : TwoColours.Cells.PriceTree :=
  ⟨t.slack, t.ceiling, t.d, t.z, t.code⟩

theorem fast_ok {t : PriceTree} {m : ℕ} {l r : Fr}
    (hm : 0 < m) (hm' : m ≤ 999) (hl : 0 < l.num) (hr : 0 < r.num)
    (h : Fast.tree m l r t.packed = true) : t.check m l r = true :=
  Fast.tree_ok hm hm' hl hr h

end AllColours.PricePilot.PriceTree
