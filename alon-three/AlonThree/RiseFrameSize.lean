module

public import AlonThree.RiseFrame

@[expose] public section

/-! # Counts and coloring for the unfilled rise -/

namespace AlonThree.Rise
open Finset ShortClauses

variable {C V : Type} {D s L loss H : ℕ}

def outerEquiv (S : Finset C) (D : ℕ) (V : Type) :
    Outer S D V ≃ ↥S × Fin D × V where
  toFun x := (⟨x.val.1,x.property⟩,x.val.2)
  invFun x := ⟨(x.1.val,x.2),x.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype C] [DecidableEq C]

def slotEquiv (S : Finset C) (D : ℕ) :
    Slot S D ≃ ↥(univ \ S : Finset C) × Fin D where
  toFun x := (⟨x.val.1,mem_sdiff.mpr ⟨mem_univ _,x.property⟩⟩,x.val.2)
  invFun x := ⟨(x.1.val,x.2),(mem_sdiff.mp x.1.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem slot_card (S : Finset C) (D : ℕ) :
    Fintype.card (Slot S D) = (Fintype.card C - S.card)*D := by
  rw [Fintype.card_congr (slotEquiv S D), Fintype.card_prod, Fintype.card_coe,
    card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]

theorem outer_card (S : Finset C) (D : ℕ) (V : Type) [Fintype V] :
    Fintype.card (Outer S D V) = S.card * D * Fintype.card V := by
  rw [Fintype.card_congr (outerEquiv S D V), Fintype.card_prod, Fintype.card_coe,
    Fintype.card_prod, Fintype.card_fin, mul_assoc]

variable [Fintype V] {G : SimpleGraph V} (B : Block V G s L loss)
    {senders : Finset C} {mark : C → C → V → Prop}
    (T : Tester C (Record (data V senders mark H)) Record.active D loss 0)

theorem outer_proper {x y : Outer senders D V} (h : (frame B T).exterior.Adj x y) :
    B.color x.val.2.2 ≠ B.color y.val.2.2 :=
  (bare B senders mark D).proper_graph B T (u := x.val) (v := y.val) h

theorem contact_proper {x : Outer senders D V} {p : Slot senders D} {v : V}
    (h : (frame B T).contact x p v) : B.color x.val.2.2 ≠ B.color v :=
  (bare B senders mark D).proper_graph B T (u := x.val) (v := atSlot p v) h

theorem outer_balanced (S : Finset C) (D : ℕ) (a b : Fin 3) :
    (univ.filter fun x : Outer S D V => B.color x.val.2.2 = a).card =
    (univ.filter fun x : Outer S D V => B.color x.val.2.2 = b).card := by
  classical
  have count (i : Fin 3) :
      (univ.filter fun x : Outer S D V => B.color x.val.2.2 = i).card =
      (univ.filter fun x : ↥S × Fin D × V => B.color x.2.2 = i).card := by
    apply card_bij (fun x _ => outerEquiv S D V x)
    · exact fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    · exact fun _ _ _ _ h => (outerEquiv S D V).injective h
    · intro y hy
      exact ⟨(outerEquiv S D V).symm y,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩,rfl⟩
  rw [count,count]
  exact balanced B a b

end AlonThree.Rise
