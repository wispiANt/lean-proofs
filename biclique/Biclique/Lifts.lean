module
public import Biclique.Serial
public section
namespace Biclique
open Finset
open scoped Classical
variable {A : Type} [Fintype A] {X Y : Family A} {R s n d D : ℕ}

/-- If fewer than R fibers are full, expansion gives more than s
surviving projections. Otherwise every surviving fiber is untouched. -/
theorem no_unique_lift (h : Loom X Y R s n d) (hs : 0 < s)
    (hn : d < n) (hd : 2 ≤ D) (V H : Finset (A × Fin D))
    (hv : V.card ≤ D*R) (hh : H.card = s)
    (only : ∀ z, substFamily Y (singletons D) z → Disjoint z V → z = H) :
    Hits (substFamily Y (singletons D)) V := by
  classical
  let Q := univ.filter fun i => fiber V i = univ
  have fq (i) : i ∈ Q ↔ fiber V i = univ := by simp [Q]
  have free (a) (ha : a ∉ Q) : ∃ t, t ∉ fiber V a :=
    not_forall.mp (mt eq_univ_of_forall (mt (fq a).mpr ha))
  have lift (i) (hi : i ∈ live Y Q) (j : Fin D) (hj : j ∉ fiber V i) :
      (i,j) ∈ H := by
    obtain ⟨y,hy,dy,iy⟩ := (mem_filter.mp hi).2
    have ok (a) (ha : a ∈ y) : ∃ u, singletons D u ∧ Disjoint u (fiber V a) := by
      obtain ⟨t,ht⟩ := free a (disjoint_left.mp dy ha)
      exact ⟨{t},card_singleton _,by simpa using ht⟩
    obtain ⟨z,hz,dz,ez⟩ := extendWord hy V ok i iy (u := {j}) (card_singleton _) (by simpa using hj)
    rw [← only z hz dz,← mem_fiber,ez]
    exact mem_singleton_self _
  have sub : live Y Q ⊆ H.image Prod.fst := by
    intro i hi
    obtain ⟨y,_,dy,iy⟩ := (mem_filter.mp hi).2
    obtain ⟨j,hj⟩ := free i (disjoint_left.mp dy iy)
    exact mem_image.mpr ⟨_,lift i hi j hj,rfl⟩
  have rQ : R ≤ Q.card := by
    by_contra! lt
    have le : (live Y Q).card ≤ s := (card_le_card sub).trans (card_image_le.trans hh.le)
    have a := h.right.residual Q
    have b := Nat.mul_le_mul_left (n*s) (show Q.card+1 ≤ R from lt)
    have c := Nat.mul_le_mul_left d le
    have e := Nat.mul_lt_mul_of_pos_right hn hs
    rw [Nat.mul_add,mul_one] at b
    omega
  have eq : Q ×ˢ (univ : Finset (Fin D)) = V := by
    apply eq_of_subset_of_card_le
    · rintro ⟨i,j⟩ hij
      exact mem_fiber.mp (by rw [(fq i).mp (mem_product.mp hij).1]; exact mem_univ _)
    rw [card_product,card_univ,Fintype.card_fin,mul_comm]
    exact hv.trans (Nat.mul_le_mul_left D rQ)
  intro z hz
  by_contra! miss
  have e := only z hz (disjoint_left.mpr miss)
  obtain ⟨y,hy,fy,_⟩ := hz
  obtain ⟨i,iy⟩ := card_pos.mp (show 0 < y.card by rwa [h.right.size y hy])
  have dy : Disjoint y Q := by
    rw [disjoint_left]
    intro a ay aq
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (fiber z a).card by rw [show _ = 1 from fy a ay]; decide)
    exact miss _ (mem_fiber.mp hj) (by rw [← eq]; exact mem_product.mpr ⟨aq,mem_univ _⟩)
  have li : i ∈ live Y Q := mem_filter.mpr ⟨mem_univ _,y,hy,dy,iy⟩
  have all : fiber z i = univ := by
    apply eq_univ_of_forall
    intro j
    rw [e,mem_fiber]
    apply lift i li
    rw [mem_fiber,← eq]
    exact fun m => disjoint_left.mp dy iy (mem_product.mp m).1
  have one : (fiber z i).card = 1 := fy i iy
  rw [all,card_univ,Fintype.card_fin] at one
  omega
end Biclique
