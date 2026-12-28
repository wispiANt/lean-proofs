module

public import Joined.Location.PrecisionKernel

@[expose] public section

namespace Window.Location

open Finset

/-- Compression across a fixed cut is the concatenation of the two
local compressions. -/
theorem compression_join_parts {m N m' N' : ℕ} (I X : Row m) (J Y : Row N)
    (hI : I.card = m') (hJ : J.card = N') :
    compression (joinParts I J) (by rw [join_parts_card,hI,hJ]) (joinParts X Y) =
      joinParts (compression I hI X) (compression J hJ Y) := by
  let u := I.orderEmbOfFin hI
  let v := J.orderEmbOfFin hJ
  have hEq : splitOrder u v =
      (joinParts I J).orderEmbOfFin (by rw [join_parts_card,hI,hJ]) := by
    apply orderEmbOfFin_unique _ _ (split_order_strict u v u.strictMono v.strictMono)
    intro i
    have hMap : univ.image (splitOrder u v) = joinParts I J := by
      rw [join_parts_image,image_orderEmbOfFin_univ I hI,image_orderEmbOfFin_univ J hJ]
    rw [← hMap]
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have hLeft {a b : ℕ} (A : Row a) (B : Row b) (i : Fin a) :
      i.castAdd b ∈ joinParts A B ↔ i ∈ A := by
    unfold joinParts
    simp only [mem_union,mem_map]
    constructor
    · rintro (⟨j,hj,he⟩ | ⟨j,_,he⟩)
      · have hh : j = i := Fin.ext (congrArg (fun z : Fin (a+b) => z.val) he)
        rwa [hh] at hj
      · have hh := congrArg Fin.val he
        change a+j.val = i.val at hh
        have := i.isLt
        omega
    · exact fun hi => Or.inl ⟨i,hi,rfl⟩
  have hRight {a b : ℕ} (A : Row a) (B : Row b) (i : Fin b) :
      i.natAdd a ∈ joinParts A B ↔ i ∈ B := by
    unfold joinParts
    simp only [mem_union,mem_map]
    constructor
    · rintro (⟨j,_,he⟩ | ⟨j,hj,he⟩)
      · have hh := congrArg Fin.val he
        change j.val = a+i.val at hh
        have := j.isLt
        omega
      · have hh := congrArg Fin.val he
        change a+j.val = a+i.val at hh
        have hj' : j = i := Fin.ext (Nat.add_left_cancel hh)
        rwa [hj'] at hj
    · exact fun hi => Or.inr ⟨i,hi,rfl⟩
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [compression,mem_filter,mem_univ,true_and]
    rw [← congrFun hEq (j.castAdd N')]
    simp only [splitOrder,Fin.append_left]
    rw [hLeft,hLeft]
    simp [u]
  · simp only [compression,mem_filter,mem_univ,true_and]
    rw [← congrFun hEq (j.natAdd m')]
    simp only [splitOrder,Fin.append_right]
    rw [hRight,hRight]
    simp [v]

end Window.Location
