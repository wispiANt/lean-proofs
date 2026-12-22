module

public import EH26.AssembleLaws
public import EH26.RenderDecision

/-! An executable upper witness uses only one catalog, one family,
one rational law, one positive game stage and two strict logarithmic
comparisons. The stage and entropy need not be chosen uniformly. -/

@[expose] public section
namespace EH26.Cofinal
open EH25.Opt Erdos838.Core EH26.Sweep.Scalar.Field.Uni.R.Enum
open EH26.Geo.Words.Game

def Bound (P : Family → Prop) (z : Rat) :=
  0 < z ∧ ∃ k, 8 ≤ k ∧ ∃ a ∈ Family.all k, P a ∧ ∃ p, a.menu.Domain p ∧
    ∃ s : Rat, 0 < s ∧ (a.menu.exactS p).Lower s ∧ (a.menu.exactN p).Upper (z*s^2)

theorem Bound.mono {P Q : Family → Prop} {z : Rat} (h : Bound P z) (f : ∀ a, P a → Q a) :
    Bound Q z := by
  obtain ⟨pos,k,b,a,m,t,w⟩ := h
  exact ⟨pos,k,b,a,m,f a t,w⟩

theorem Bound.sound {z : Rat} (h : Bound Marked z)
    (x : Rat) (hx : Geo.tests.belowSup x) : x ≤ z := by
  obtain ⟨pos,k,b,a,m,w,p,hp,s,sp,low,high⟩ := h
  obtain ⟨j,_,hj⟩ := (Menu.exact_match (a.regular m) hp).1.lower low
  obtain ⟨l,_,hl⟩ := (Menu.exact_match (a.regular m) hp).2.upper high
  obtain ⟨t,lim,q⟩ := product_fine product k b a m w p hp x hx (j+l)
  let v := catalog.sample a p t
  have first : s < v.S := hj t (by omega)
  have last : v.N < z*s^2 := hl t (by omega)
  have vp : 0 < v.S := by grind
  have ord : s^2 ≤ v.S^2 := by
    have u := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt first) (Rat.le_of_lt sp)
    have i := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt first) (Rat.le_of_lt vp)
    simp only [Rat.pow_succ]
    grind
  have g := Rat.mul_le_mul_of_nonneg_left ord (Rat.le_of_lt pos)
  exact Rat.le_trans (q vp) (Rat.le_of_lt ((Rat.div_lt_iff (Rat.pow_pos vp)).mpr
    (by grind)))

abbrev Test := Family → Nat → Bool
def Seen (yes : Test) (a : Family) := ∃ i, yes a i = true

def Found (yes : Test) (a : Family) :=
  a ∈ Speed.families Speed.screened a.k ∧ Seen yes a

theorem legal {k : Nat} {a : Family} (h : a ∈ Speed.families Speed.screened k) :
    a ∈ Family.all k := by
  obtain ⟨eq,sub,ne,_⟩ := Speed.families_iff.mp h
  exact (Family.all_iff _ _).mpr ⟨eq,sub.trans (Speed.screened_sound k),ne⟩

end EH26.Cofinal
