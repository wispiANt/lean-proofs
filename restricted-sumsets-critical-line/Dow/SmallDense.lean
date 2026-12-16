module

public import Dow.SmallArc
public import Dow.PeriodMain

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open Finset
namespace Dow

theorem loss_sub_right {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {X Y : Finset G} {h : ℕ} (hg : Fintype.card G ≤ #X + #Y + h) (i j : G) :
    loss Y (i-j) ≤ #(fiber X Y i) + #(fiber X Y j) + h := by
  have hs : loss Y (i-j) ≤ #(fiber X Y i ∪ holes X Y j) := by
    apply card_le_card_of_injOn (fun y => y+i) _ (add_left_injective i).injOn
    intro y hy
    obtain ⟨hy,hn⟩ := mem_filter.mp hy
    by_cases hx : y+i ∈ X
    · exact mem_union_left _ (mem_fiber.mpr ⟨hx,by simpa using hy⟩)
    exact mem_union_right _ (mem_fiber.mpr
      ⟨mem_compl.mpr hx,mem_compl.mpr (by rwa [add_sub_assoc])⟩)
  exact (hs.trans (card_union_le _ _)).trans (by
    rw [add_assoc]
    exact Nat.add_le_add_left (holes_card_le hg _) _)

variable {p : ℕ} [Fact p.Prime] {X Y D F : Finset (ZMod p)} {h r : ℕ}

/-- Application of the progression lemma when the missing family is small
compared with both summands. -/
theorem dense_period
    (hd : Degree X Y D r) (hf : F ⊆ D) (hs : #X + #Y + h = p)
    (hdc : #D = h+2*r+2) (hsz : 10^25*#D ≤ #X) (hxy : #X ≤ #Y)
    (hh : 1000*(r+1) ≤ h) (hfc : 9999*h ≤ 10000*#F)
    (hu : ∀ i ∈ F, 10000*#(fiber X Y i) ≤ h) : False := by
  have hf' := card_le_card hf
  have hlarge : 10^25*#F ≤ #X := (Nat.mul_le_mul_left _ hf').trans hsz
  have hg : Fintype.card (ZMod p) ≤ #X + #Y + h := by rw [ZMod.card,hs]
  have hper (i : ZMod p) (hi : i ∈ F) (j : ZMod p) (hj : j ∈ F) :
      1000 * loss Y (i-j) ≤ 1002 * (#F-1) := by
    have := loss_sub_right hg i j
    have := hu i hi
    have := hu j hj
    omega
  obtain ⟨t,ht,b,hb,L,hL,_,ha⟩ := near_V Y F (by omega) (by omega) (by omega) hper
  have := hu b hb
  exact Cut.dense_contradiction hd hf ha ht hs hdc (by omega) hxy hh
    (by omega) (by omega) (by omega)

end Dow
