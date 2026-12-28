module

public import PriceOrigin
public import PositiveGrid
public import Compact

@[expose] public section

/- PriceTree from PriceAtlas.lean without mesh dependencies. -/
open Set
namespace AllColours.PricePilot
open TwoColours TwoColours.Reduced

structure PriceTree where
  slack : Fr
  ceiling : Fr
  d : Fr
  z : Fr
  code : ℕ

namespace PriceTree
variable (p : PriceTree) (m : ℕ) (l r : Fr)

def check :=
  let tree := Fr.unpack l p.code
  if p.slack.le (Fr.nat 0) then
    Fr.originTest m l r p.ceiling p.d p.z &&
    tree.check m l r p.ceiling p.d (Fr.root l)
  else
    (p.d.pow 2).le p.slack &&
    tree.positive m l r p.slack p.ceiling p.d (Fr.root l)

variable {p m l r}

theorem sound (hm : 0 < m) (hl : 0 < l.val) (hr : 0 < r.val)
    (ok : p.check m l r = true) :
    ∀ ρ ∈ Icc l.val r.val, FreeBound m ρ p.slack.val p.ceiling.val := by
  simp only [check,Fr.vle,Fr.vnat,Nat.cast_zero] at ok
  split at ok
  next h =>
    rw [le_antisymm h p.slack.nn]
    rw [Bool.and_eq_true] at ok
    exact Fr.complete hm hl hr (Fr.origin_ok hm hl hr ok.1) ok.2
  next h =>
    rw [Bool.and_eq_true] at ok
    exact Fr.positive_bound hm hl hr (not_le.mp h)
      (by simpa using ok.1) ok.2

end PriceTree
end AllColours.PricePilot
