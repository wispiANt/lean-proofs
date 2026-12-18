module
public import Loom.Defs
import Loom.Star
@[expose] public section
namespace Loom
open Finset
variable {V : Type} [DecidableEq V] {r m : ℕ}
def Exact (H : Fin m → Family V) (i : Fin m) (e : Finset V) : Prop :=
  ∀ j, i ≠ j → ∀ f ∈ H j, (e ∩ f).card = 1

theorem star_bound (hr : 2 ≤ r) (hm : r+2 ≤ m) {H : Fin m → Family V}
    (hs : System r H)
    (cover : ∀ i (s : Finset V), (∀ e ∈ H i, ∃ x ∈ e, x ∈ s) → r ≤ s.card)
    (v : V) (S : Finset (Fin m)) (good : ∀ i ∈ S, ∃ e ∈ H i, v ∈ e ∧ Exact H i e) :
    S.card ≤ r-2 := by
  by_contra! h
  obtain ⟨T, sub, ht⟩ := exists_subset_card_eq (show r-1 ≤ S.card by omega)
  let I := (equivFinOfCardEq ht).symm
  have star (i : Fin (r-1)) := good (I i) (sub (I i).property)
  choose F mem through ex using star
  have hc : 3 ≤ Tᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨U,hu,hu3⟩ := exists_subset_card_eq hc
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp hu3
  have out (j) (hj : j ∈ ({a,b,c} : Finset (Fin m))) (i : Fin (r-1)) :
      (I i).val ≠ j := by
    intro he
    exact mem_compl.mp (hu hj) (he ▸ (I i).property)
  have oa := out a (by simp)
  have ob := out b (by simp)
  have oc := out c (by simp)
  have sep (i) (j) (hij : (I i).val ≠ j) (f) (hf : f ∈ H j) (hv : v ∈ f)
      (x) (hx : x ∈ F i) (hxf : x ∈ f) : x = v :=
    card_le_one.mp (ex i j hij f hf).le x (mem_inter.mpr ⟨hx,hxf⟩)
      v (mem_inter.mpr ⟨through i,hv⟩)
  have hit (i j) (hij : i ≠ j) (f) (hf : f ∈ H j) (e) (he : e ∈ H i) :
      ∃ x ∈ e, x ∈ f := by
    obtain ⟨x,hx⟩ := hs.2 i j hij e he f hf
    exact ⟨x,mem_inter.mp hx⟩
  have cstar : ∃ e ∈ H c, v ∈ e := by
    let i : Fin (r-1) := ⟨0,by omega⟩
    by_contra! hn
    have small := cover c ((F i).erase v) (by
      intro e he
      obtain ⟨x,xe,xf⟩ := hit c _ (oc i).symm _ (mem i) e he
      exact ⟨x,xe,mem_erase.mpr ⟨by rintro rfl; exact hn e he xe,xf⟩⟩)
    rw [card_erase_of_mem (through i), hs.1 _ _ (mem i)] at small
    omega
  obtain ⟨C,hC,vC⟩ := cstar
  have same (D) (hD : D ∈ H b) (vD : v ∈ D) : D = C := by
    have eq : r-1+1 = r := by omega
    apply LoomMoments.star_unique v F (H a) D C (by rw [eq,hs.1 b D hD])
      (by rw [eq,hs.1 c C hC]) vD vC (by rw [eq]; exact cover a)
      (by rw [eq]; exact hs.1 a)
    · intro i j x xi xj xv
      by_contra ne
      have ij : (I i).val ≠ (I j).val := fun hh => ne (I.injective (Subtype.ext hh))
      exact xv (sep i _ ij _ (mem j) (through j) x xi xj)
    · exact fun i => sep i b (ob i) D hD vD
    · exact fun i => sep i c (oc i) C hC vC
    · exact fun e he i => hit a _ (oa i).symm _ (mem i) e he
    · exact hit a b ab D hD
    · exact hit a c ac C hC
  have small := cover b (C.erase v) (by
    intro e he
    by_cases ve : v ∈ e
    · obtain rfl := same e he ve
      obtain ⟨x,hx,ne⟩ := exists_mem_ne (show 1 < e.card by rw [hs.1 b _ he]; omega) v
      exact ⟨x,hx,mem_erase.mpr ⟨ne,hx⟩⟩
    obtain ⟨x,xe,xc⟩ := hit b c bc C hC e he
    exact ⟨x,xe,mem_erase.mpr ⟨by rintro rfl; exact ve xe,xc⟩⟩)
  rw [card_erase_of_mem vC, hs.1 c _ hC] at small
  omega
end Loom
