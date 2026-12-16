module

public import Dow.Restricted
public import Dow.Boundary
public import Dow.Threshold
public import Dow.Uniform

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! The maximum is expressed as an integer so configurations with negative
loss retain their actual value. -/
open Finset
open scoped Pointwise
namespace Dow

def losses (p r h : ℕ) [NeZero p] : Set ℤ :=
  {z | ∃ (A B : Finset (ZMod p)) (R : Finset (ZMod p × ZMod p)),
    A.Nonempty ∧ B.Nonempty ∧ #A + #B = p-h ∧ Admissible A B R r ∧
      z = (#A : ℤ) + #B - 1 - #(restricted A B R)}

def exactLoss (n r : ℕ) : ℤ :=
  if n ≤ 2*r then (n : ℤ)-1 else if n = 2*r+1 then (2:ℤ)*r-1 else 2*r

variable {p : ℕ} [Fact p.Prime] {r h : ℕ}

theorem maximum_of_ordered (hh : h + 2 ≤ p)
    (hu : ∀ X Y D : Finset (ZMod p), X.Nonempty → Y.Nonempty → Degree X Y D r →
      #X + #Y + h = p → #X ≤ #Y → #D ≤ h + 2*r + 1) :
    IsGreatest (losses p r h) (exactLoss (p-h) r) := by
  have upper (X Y D : Finset (ZMod p)) (hx : X.Nonempty) (hy : Y.Nonempty)
      (hd : Degree X Y D r) (hn : #X + #Y = p-h) :
      #D + endpointLive (p-h) r ≤ p := by
    by_cases hb : #X + #Y ≤ 2*r+1
    · rw [← hn]
      exact boundary_upper hx hy hd hb
    have hc : #D ≤ h + 2*r + 1 := by
      rcases le_total #X #Y with he|he
      · exact hu X Y D hx hy hd (by omega) he
      · simpa only [card_neg] using hu Y X (-D) hy hx hd.swap (by omega) he
    unfold endpointLive
    split_ifs <;> omega
  have formula : exactLoss (p-h) r = ((p-h : ℕ) : ℤ) - 1 - endpointLive (p-h) r := by
    unfold exactLoss endpointLive
    split_ifs <;> omega
  have live (A B : Finset (ZMod p)) (R : Finset (ZMod p × ZMod p))
      (ha : A.Nonempty) (hb : B.Nonempty) (hn : #A + #B = p-h) (hd : Admissible A B R r) :
      endpointLive (p-h) r ≤ #(restricted A B R) := by
    have he := upper _ _ _ ha (by simpa) hd.missing (by simpa)
    rw [card_compl,ZMod.card] at he
    omega
  constructor
  · obtain ⟨X,Y,D,hx,hy,hn,hd,hcard⟩ := endpoint_example (p := p) (n := p-h) (r := r)
      (by omega) (by omega)
    obtain ⟨R,hR,hmiss⟩ := hd.attain
    have hn' : #X + #(-Y) = p-h := by simpa
    have hy' : (-Y).Nonempty := by simpa
    refine ⟨X,-Y,R,hx,hy',hn',hR,?_⟩
    have := live _ _ _ hx hy' hn' hR
    have hb := card_le_univ (restricted X (-Y) R)
    rw [ZMod.card] at hb
    rw [card_compl,ZMod.card] at hmiss
    omega
  · rintro z ⟨A,B,R,ha,hb,hn,hd,rfl⟩
    have := live _ _ _ ha hb hn hd
    omega

theorem question42_uniform (hr : 0 < r) (hh : h+2 ≤ p)
    (hg : 10^1550*(r : ℝ)*Real.log p ≤ h)
    (hc : 5^(10^1550*r) < p ∨ (10^1550*r ≤ p-h ∧ 10^1550*r^2 ≤ h) ∨
      10^1550*(r : ℝ)*Real.log p ≤ ((p-h : ℕ) : ℝ)) :
    IsGreatest (losses p r h) (exactLoss (p-h) r) := by
  apply maximum_of_ordered hh
  intro X Y D hx hy hd hs hxy
  rw [show p-h = #X+#Y by omega] at hc
  exact exact_ordered_uniform hx hy hd hr hs hxy hg hc

end Dow
