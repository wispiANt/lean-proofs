module

public import EH25.OptCuts
public import EH25.OptUniverse

/-!
The optimization theorem with geometric hypotheses expressed entirely by
power comparisons on rational numbers. No appeal to a series approximation
or a grid point in these hypotheses.
-/

@[expose] public section
namespace EH25.Opt
open Erdos838 Erdos838.Core

/-- Product for positive lower tests. The p = 1 branch is the zero-entropy
case. Otherwise s is strictly above S and z s² is strictly below N. -/
def Product (marked : Family → Prop) (t : Core.Tests) :=
  ∀ k, 8 ≤ k → ∀ a ∈ Family.all k, marked a → ∀ p, a.menu.Domain p →
    ∀ z, t.belowSup z → 0 < z →
    (a.menu.exactS p).p = 1 ∨ ∃ s : Rat, 0 < s ∧
      (a.menu.exactS p).Upper s ∧ (a.menu.exactN p).Lower (z*s^2)

variable {marked : Family → Prop} {t : Core.Tests}

private theorem sqmono {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) : x^2 ≤ y^2 := by
  have a := Rat.mul_le_mul_of_nonneg_right h hx
  have b := Rat.mul_le_mul_of_nonneg_left h (Rat.le_trans hx h)
  simp only [Rat.pow_succ]
  grind

theorem product_fine (h : Product marked t) (k : Nat) (hk : 8 ≤ k) (a : Family)
    (ha : a ∈ Family.all k) (hm : marked a) (p : Point) (hp : a.menu.Domain p)
    (z : Rat) (hz : t.belowSup z) (N : Nat) :
    ∃ m ≥ N, 0 < (catalog.sample a p m).S → z ≤ (catalog.sample a p m).ratio := by
  let X := fun n => a.menu.d.sample (atom n) p
  have r := a.regular ha
  by_cases hpos : 0 < z
  · rcases h k hk a ha hm p hp z hz hpos with e | ⟨s,_,hu,hl⟩
    · refine ⟨N+1,by omega,fun hS => ?_⟩
      have v := Menu.degenerate r hp e (N+1) (by omega)
      change 0 < (X (N+1)).S at hS
      exact False.elim ((Rat.not_le.mpr hS) v)
    · obtain ⟨A,_,e⟩ := (Menu.exact_match r hp).1.upper hu
      obtain ⟨B,_,f⟩ := (Menu.exact_match r hp).2.lower hl
      let m := N+A+B
      refine ⟨m,by unfold m; omega,fun hs => ?_⟩
      change 0 < (X m).S at hs
      have g : (X m).S < s := e m (by unfold m; omega)
      have l : z*s^2 < (X m).N := f m (by unfold m; omega)
      have w := Rat.mul_le_mul_of_nonneg_left (sqmono (Rat.le_of_lt hs) (Rat.le_of_lt g))
        (Rat.le_of_lt hpos)
      change z ≤ (X m).ratio
      exact Rat.le_of_lt ((Rat.lt_div_iff (Rat.pow_pos (n:=2) hs)).mpr (by grind))
  · let m := N+1
    refine ⟨m,by unfold m; omega,fun hs => ?_⟩
    have v := (Menu.numerator_range r hp (show 0 < m by unfold m; omega)).1
    have w : 0 ≤ (X m).ratio :=
      Rat.mul_nonneg v (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos hs)))
    exact Rat.le_trans (by grind) w

end EH25.Opt
