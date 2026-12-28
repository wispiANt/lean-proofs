module

public import Joined.Tree.PureTreeGeometry

@[expose] public section

open Finset Window

namespace WindowTree

/-- The prescribed initial deletion of floor(r/500) labels leaves
enough room for the same integer root budget as the untouched split. -/
theorem pure_deleted_tree_root_budget (a : Parameters) (K J q d : ℕ)
    (hK : K ≤ a.d) (hm : width a K ≤ a.n)
    (htr : a.r ≤ 100*a.t) (hu : 0 ≤ a.u) (hr : q*q ≤ a.r)
    (hJ : 8 ≤ J) (hq : 1000*J < q) (hd : d ≤ a.r/500) :
    let v := Split.pure a K
    let z₀ := J*a.r/q+1
    2 ≤ z₀ ∧ z₀+d ≤ a.t ∧ v.N+z₀ ≤ a.r*v.g ∧
      a.r*K ≤ v.m-d ∧ (v.m-d)+d = a.t+a.r*K := by
  intro v z₀
  obtain ⟨hz,_,hg⟩ := pure_tree_root_budget a K J q hK hm htr hu hr hJ hq
  have hq₀ : 0 < q := by omega
  have hJ₀ : 0 < J := by omega
  let z := J*a.r/q
  have hz' : z*q ≤ J*a.r := Nat.div_mul_le_self ..
  have hqz : z*(1000*J) ≤ z*q := Nat.mul_le_mul_left _ hq.le
  have hprod : J*(1000*z) ≤ J*a.r := by
    rw [show J*(1000*z) = z*(1000*J) by ring]
    exact hqz.trans hz'
  have hsub : 1000*z ≤ a.r := Nat.le_of_mul_le_mul_left hprod hJ₀
  have hd500 : d*500 ≤ a.r := (Nat.mul_le_mul_right _ hd).trans (Nat.div_mul_le_self ..)
  have hr' : 1000 ≤ a.r := (show 1000 ≤ q by omega).trans
    ((Nat.le_mul_of_pos_right q hq₀).trans hr)
  have hzt : z₀+d ≤ a.t := by
    change z+1+d ≤ a.t
    omega
  have hD : d ≤ a.t := by omega
  have he : v.m = a.t+a.r*K := rfl
  have hDm : d ≤ v.m := by rw [he]; omega
  refine ⟨hz,hzt,hg,?_,?_⟩
  · rw [he]
    omega
  · rw [Nat.sub_add_cancel hDm,he]

end WindowTree
