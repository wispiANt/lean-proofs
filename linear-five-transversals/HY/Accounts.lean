module
public import HY.Population
@[expose] public section
noncomputable section
namespace HenningYeo.Prices
open Finset Classical
variable {α : Type*} [DecidableEq α]
def minima (V : Finset α) (E : Finset (Finset α)) :=
  V.powerset.filter fun T => Minimum V E T
omit [DecidableEq α] in
theorem mem_minima {V T : Finset α} {E : Finset (Finset α)} :
    T ∈ minima V E ↔ Minimum V E T := by
  rw [minima,mem_filter]
  exact ⟨And.right,fun h => ⟨mem_powerset.mpr h.1,h⟩⟩
variable (E : Finset (Finset α)) (T : Finset α) (x : α) (e : Finset α)
def fee : ℤ :=
  let b := profile E T x
  let j := mult T e
  let r := red E T e
  let a := (feeders E T e).card
  if x ∈ T then rate 1 b j (r - light b) a
  else rate 0 b j (if 1 < j then r else 0) (a + owner j r - (incoming E T x).card)
def color : ℤ :=
  let j := mult T e
  let r := red E T e
  let a := (feeders E T e).card
  if x ∈ T then edgesPrice j r a (1 + light (profile E T x))
  else edgesPrice j r a 0 + (((incoming E T x).card : ℤ) - owner j r) * sumPrice j r a
def localCost : ℤ :=
  let b := profile E T x
  let j := mult T e
  let r := red E T e
  let a := (feeders E T e).card
  if x ∈ T then insideCost b j r a + (if Marked E T e then markCost b a else 0)
  else outsideCost b (incoming E T x).card j r a
def exchangeTerm : ℤ :=
  if x ∈ T then
    if Marked E T e then
      (((feeders E T e).card : ℤ) - 2 * ((freq (profile E T x) 2 : ℤ) - 1)) *
        thirdPrice (feeders E T e).card - 3 * exchangePrice
    else 0
  else 0
def pairTerm : ℤ :=
  let b := profile E T x
  if x ∈ T ∧ freq b 1 = 2 then
    twoPrice b + ∑ f ∈ star E x,
      ((if mult T f = 1 then privatePrice b (feeders E T f).card else 0) +
       (if mult T f = 2 ∧ red E T f = 1 then neighborPrice b else 0))
  else 0
end HenningYeo.Prices
