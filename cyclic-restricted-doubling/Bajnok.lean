module

public import Bajnok.OffDiagonal
public import Bajnok.Minimum
public import Bajnok.Bound

@[expose] public section

open Finset
open scoped Pointwise
namespace Bajnok
variable {n m : ℕ} [NeZero n]

/-- The diagonal unique-representation case of Wang, Proposition 2.1.
Here the two sets need not be nested. -/
theorem wang_diagonal {A B : Finset (ZMod n)} {a : ZMod n} (u : UniqueAt A B a) :
    A.card+B.card ≤ (wedge A B).card + 3 := by
  by_contra! bad
  obtain ⟨χ⟩ := Wang.exists_char (n := n)
  obtain ⟨c,w,v,inj,nz,root,sep,wn,vn,d⟩ := Wang.reduction χ u (by omega)
  have h := Wang.finish inj nz root sep wn vn d
  have sub : wedge A B ⊆ A+B := by
    intro z hz
    obtain ⟨x,hx,y,hy,_,e⟩ := mem_wedge.mp hz
    exact mem_add.mpr ⟨_,hx,_,hy,e⟩
  rw [card_sdiff_of_subset sub] at h
  have := ordinary A B a u
  omega

/-- Number of ordered representations of z in A+B. -/
def representations (A B : Finset (ZMod n)) (z : ZMod n) :=
  (A.filter fun x => z-x ∈ B).card

/-- Wang, Proposition 2.1, in pointwise form. Taking a sum z of least
multiplicity gives (1.2). -/
theorem wang_proposition_2_1 (A B : Finset (ZMod n)) (z : ZMod n) (hz : z ∈ A+B) :
    A.card+B.card ≤ (wedge A B).card + 2 + representations A B z := by
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  let L := A.filter fun p => x+y-p ∈ B
  have xl : x ∈ L := mem_filter.mpr ⟨hx,by simpa using hy⟩
  let T := A \ L.erase x
  have xt : x ∈ T := mem_sdiff.mpr ⟨hx,notMem_erase _ _⟩
  have uniq (a) (ha : a ∈ T) (b) (hb : b ∈ B) (e : a+b = x+y) : a=x ∧ b=y := by
    have al : a ∈ L := mem_filter.mpr ⟨(mem_sdiff.mp ha).1,by rw [← e,add_sub_cancel_left]; exact hb⟩
    have ax : a=x := by
      by_contra ne
      exact (mem_sdiff.mp ha).2 (mem_erase.mpr ⟨ne,al⟩)
    exact ⟨ax,add_left_cancel (ax ▸ e : x+b=x+y)⟩
  have bound : T.card + B.card ≤ (wedge T B).card + 3 := by
    by_contra! bad
    have eq := Wang.off_diagonal xt hy uniq (by omega)
    subst y
    exact (not_le.mpr bad) (wang_diagonal (a := x) ⟨xt,hy,uniq⟩)
  have sub : T ⊆ A := sdiff_subset
  have le : (wedge T B).card ≤ (wedge A B).card := by
    apply card_le_card
    intro z hz
    obtain ⟨p,hp,q,hq,ne,e⟩ := mem_wedge.mp hz
    exact mem_wedge.mpr ⟨_,sub hp,_,hq,ne,e⟩
  have cnt : T.card = A.card - (L.card-1) := by
    unfold T
    rw [card_sdiff_of_subset ((erase_subset _ _).trans (filter_subset _ _)),card_erase_of_mem xl]
  have pos := card_pos.mpr (show L.Nonempty from ⟨x,xl⟩)
  change A.card + B.card ≤ (wedge A B).card + 2 + L.card
  omega

theorem nested (n : ℕ) [NeZero n] : NestedBound n :=
  fun _ _ _ _ u => wang_diagonal u

end Bajnok
