module
public import Biclique.Product
@[expose] public section
namespace Biclique
open Finset
open scoped Classical
variable {D : ℕ}
def whole (D : ℕ) : Family (Fin D) := fun x => x = univ
def singletons (D : ℕ) : Family (Fin D) := fun x => x.card = 1
theorem serial : Loom (whole D) (singletons D) D 1 1 1 := by
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_⟩
  · rintro x rfl; simp
  · exact fun v => ⟨_,rfl,mem_univ v⟩
  · intro W hit le
    obtain ⟨v,_,hv⟩ := hit univ rfl
    exact le_antisymm le (card_pos.mpr ⟨v,hv⟩)
  · intro W
    by_cases e : W = ∅
    · subst W
      have eq : live (whole D) ∅ = univ := by
        ext v; simp only [live,mem_filter,mem_univ,true_and,iff_true]; exact ⟨univ,rfl,by simp,mem_univ _⟩
      simp [eq]
    have h := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
    simpa using (Nat.le_add_left (D*W.card) (live (whole D) W).card).trans'
      (Nat.le_mul_of_pos_right D h)
  · exact fun _ h => h
  · exact fun v => ⟨{v},card_singleton _,mem_singleton_self _⟩
  · intro W hit _
    apply eq_univ_of_forall
    intro v
    obtain ⟨u,hu,hw⟩ := hit {v} (card_singleton v)
    rwa [mem_singleton.mp hu] at hw
  · intro W
    have sub : Wᶜ ⊆ live (singletons D) W := by
      intro v hv
      simp only [live,mem_filter,mem_univ,true_and]; exact ⟨{v},card_singleton _,by simpa using mem_compl.mp hv,
        mem_singleton_self _⟩
    have h := card_le_card sub
    rw [card_compl,Fintype.card_fin] at h
    simp; omega
  · rintro x y rfl hy
    obtain ⟨v,rfl⟩ := card_eq_one.mp hy
    exact ⟨v,⟨mem_univ _,mem_singleton_self _⟩,fun w hw => mem_singleton.mp hw.2⟩

variable {A : Type} [Fintype A] {X : Family A} {s : ℕ}
def Spread {B : Type} [Fintype B] (F : Family B) (s : ℕ) :=
  ∀ W E : Finset B, (∀ x, F x → Disjoint x W → (x ∩ E).card ≤ 4*s) →
    10*(live F W ∩ E).card ≤ (live F W).card

theorem spreadSerial :
    Spread (substFamily X (whole (100*s))) s := by
  intro W E h
  let Z := live (substFamily X (whole (100*s))) W
  let : DecidableEq (A × Fin (100*s)) := Classical.typeDecidableEq _
  rw [← fiber_card,← fiber_card Z, mul_sum]
  apply sum_le_sum
  intro i _
  by_cases emp : fiber (Z ∩ E) i = ∅
  · change 10*(fiber (Z ∩ E) i).card ≤ _; rw [emp]; simp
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
  have bound : (x ∩ E).card ≤ 4*s := h x hx dx
  change 10*(fiber (Z ∩ E) i).card ≤ _
  omega
end Biclique
