module
public import Biclique.Serial
@[expose] public section
namespace Biclique
open Finset
open scoped Classical
variable {D : ℕ} {A : Type} [Fintype A] {X : Family A}
def Half {B : Type} [Fintype B] (F : Family B) (s : ℕ) :=
  ∀ W E : Finset B, (∀ x, F x → Disjoint x W → (x ∩ E).card ≤ s/2) →
    2*(live F W ∩ E).card ≤ (live F W).card

theorem halfSerial :
    Half (substFamily X (whole D)) D := by
  intro W E h
  let Z := live (substFamily X (whole D)) W
  let : DecidableEq (A × Fin D) := Classical.typeDecidableEq _
  rw [← fiber_card,← fiber_card Z, mul_sum]
  apply sum_le_sum
  intro i _
  by_cases emp : fiber (Z ∩ E) i = ∅
  · change 2*(fiber (Z ∩ E) i).card ≤ _; rw [emp]; simp
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr emp
  obtain ⟨hz,_⟩ := mem_inter.mp (mem_fiber.mp hj)
  obtain ⟨x,hx,dx,ij⟩ := (mem_filter.mp hz).2
  have he : fiber x i = univ := by
    obtain ⟨a,_,hf,hg⟩ := hx
    by_cases hi : i ∈ a
    · exact hf _ hi
    · have m := mem_fiber.mpr ij
      rw [hg i hi] at m; simp at m
  have eq : fiber Z i = univ := by
    apply eq_univ_of_forall
    intro l
    apply mem_fiber.mpr
    simp only [Z, live,mem_filter,mem_univ,true_and]
    exact ⟨x,hx,dx,mem_fiber.mp (by rw [he]; exact mem_univ _)⟩
  have le : (fiber (Z ∩ E) i).card ≤ (x ∩ E).card := by
    apply card_le_card_of_injOn (fun l => (i,l))
    · intro l hl
      exact mem_inter.mpr ⟨mem_fiber.mp (by rw [he]; exact mem_univ _),
        (mem_inter.mp (mem_fiber.mp hl)).2⟩
    · exact fun _ _ _ _ h' => (Prod.mk.inj h').2
  rw [eq,card_univ,Fintype.card_fin]
  have bound : (x ∩ E).card ≤ D/2 := h x hx dx
  change 2*(fiber (Z ∩ E) i).card ≤ _
  omega
end Biclique
