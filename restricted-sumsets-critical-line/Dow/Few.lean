module

public import Dow.ColorMedium
public import Dow.ColorFinal
public import Dow.Exact

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open Finset
namespace Dow

set_option exponentiation.threshold 1600 in
/-- In the logarithmic window, a violation of the exact bound forces all
but a bounded number of labels to have multiplicity above the coloring cutoff. -/
theorem few_light {p : ℕ} [Fact p.Prime] {X Y D : Finset (ZMod p)} {r h : ℕ}
    (hx : X.Nonempty) (hy : Y.Nonempty) (hd : Degree X Y D r) (hr : 0 < r)
    (hs : #X + #Y + h = p) (hxy : #X ≤ #Y) (hbad : h+2*r+1 < #D)
    (hg : 10^1550*(r+1)^2 ≤ Nat.log 2 p)
    (hm : 100000 * (100*r+21000*r*((40008*r+1)*
      (Nat.log 2 (1+80016*(Nat.log 2 p*(Nat.log 2 p)^20))+1))) ≤ Nat.log 2 p)
    (hp : 5^(10^1550*r)<p) (hl : Nat.log 2 p ≤ h) (hu : h ≤ 10^10*(r+1)*Nat.log 2 p) :
    #(D.filter fun i => #(fiber X Y i) ≤ 8*r*h) < 10^12*(r+1)^2 := by
  by_contra! hc
  have hhi := high_count hg hu hxy hs hd hc
  have hr1 : r ≤ (r+1)^2 := by nlinarith
  have hr2 : r^2 ≤ (r+1)^2 := by nlinarith
  apply hbad.not_ge
  refine exact_upper hx hy hd hr hs hxy (by omega) (Or.inr hp) (Or.inl (by omega)) ?_
  let E := D.filter fun i => h < 10000 * #(fiber X Y i)
  let M := E.filter fun i => #(fiber X Y i) ≤ (Nat.log 2 p)^20
  have hsM : M ⊆ D := (filter_subset ..).trans (filter_subset ..)
  have hmid := medium_card (hd.mono hsM) hs.ge hr (by omega)
    (fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).2)
    (U := (Nat.log 2 p)^20) (fun _ hi => (mem_filter.mp hi).2)
  have ht := E.card_filter_add_card_filter_not (fun i => #(fiber X Y i) ≤ (Nat.log 2 p)^20)
  simp only [not_le] at ht
  have hsub := card_le_card (filter_subset_filter (fun i => (Nat.log 2 p)^20 < #(fiber X Y i))
    (show E ⊆ D from filter_subset ..))
  change 10000 * #E ≤ h
  unfold M at hmid
  omega

end Dow
