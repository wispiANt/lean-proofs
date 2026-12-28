module

public import Mathlib.Data.Fin.Tuple.Basic
public import Joined.Location.CompressionOrder
public import Joined.Location.DeletionOrder

@[expose] public section

namespace Window.Location

open Finset

theorem ordered_embedding_shift_le {l L : ℕ} (R : Fin l ↪o Fin L)
    (hl : l ≤ L) (x : Fin l) : (R x).val ≤ x.val+(L-l) := by
  have hSub : (Ici x).image R ⊆ Ici (R x) := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact mem_Ici.mpr (R.monotone (mem_Ici.mp hj))
  have hh := card_le_card hSub
  rw [card_image_of_injective _ R.injective,Fin.card_Ici,Fin.card_Ici] at hh
  have hx := x.isLt
  have hy := (R x).isLt
  omega

def splitOrder {a b k l : ℕ} (x : Fin k → Fin a) (y : Fin l → Fin b) :
    Fin (k+l) → Fin (a+b) :=
  Fin.append (fun i => (x i).castAdd b) (fun i => (y i).natAdd a)

theorem split_order_strict {a b k l : ℕ} (x : Fin k → Fin a) (y : Fin l → Fin b)
    (hx : StrictMono x) (hy : StrictMono y) : StrictMono (splitOrder x y) := by
  intro i j h
  refine Fin.addCases (fun u => ?_) (fun u => ?_) i h
  · refine Fin.addCases (fun v h' => ?_) (fun v _ => ?_) j
    · simp only [splitOrder,Fin.append_left] at *
      exact hx h'
    · simp only [splitOrder,Fin.append_left,Fin.append_right]
      change (x u).val < a+(y v).val
      have := (x u).isLt
      omega
  · refine Fin.addCases (fun v h' => ?_) (fun v h' => ?_) j
    · have hu := v.isLt
      change k+u.val < v.val at h'
      omega
    · simp only [splitOrder,Fin.append_right]
      have hh : u < v := by change k+u.val < k+v.val at h'; change u.val < v.val; omega
      exact (Fin.natAddOrderEmb a).strictMono (hy hh)

/-- The coupling in §20.1 preserves rank and moves every sorted one
at most h places to the right. The inside coordinates are embedded;
on the outside the retained coordinates have been compressed. -/
theorem split_placement_dominated {m' m N' N k l : ℕ} (hm : m' ≤ m) (_hN : N ≤ N')
    (hd : k+l ≤ m+N) (R : Fin m' ↪o Fin m) (S : Fin N ↪o Fin N')
    (x : Fin k → Fin m') (y : Fin l → Fin N) (hx : StrictMono x) (hy : StrictMono y)
    (f : Test (m+N)) (hf : ShiftedTest (d := k+l) f) :
    f (univ.image (splitOrder (fun i => R (x i)) y)) ≤
      f (univ.image (capped_end_placement hd (m-m')
        (splitOrder x (fun i => S (y i))))) := by
  apply capped_end_test_dominates hd (m-m') (splitOrder x (fun i => S (y i)))
    (split_order_strict x _ hx (S.strictMono.comp hy)) (splitOrder (fun i => R (x i)) y)
    (split_order_strict _ y (R.strictMono.comp hx) hy) _ f hf
  intro i
  refine Fin.addCases (fun u => ?_) (fun v => ?_) i
  · simp only [splitOrder,Fin.append_left,Fin.val_castAdd]
    exact ordered_embedding_shift_le R hm (x u)
  · simp only [splitOrder,Fin.append_right,Fin.val_natAdd]
    have hSub : (Iic (y v)).image S ⊆ Iic (S (y v)) := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      exact mem_Iic.mpr (S.monotone (mem_Iic.mp hj))
    have hh := card_le_card hSub
    rw [card_image_of_injective _ S.injective,Fin.card_Iic,Fin.card_Iic] at hh
    omega

end Window.Location
