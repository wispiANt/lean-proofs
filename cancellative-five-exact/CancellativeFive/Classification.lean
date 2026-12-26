module

public import CancellativeFive.Representatives
public import CancellativeFive.SortParts

@[expose] public section

namespace CancellativeFive
open Finset
variable {n : ℕ} {H : Finset (Finset (Fin n))}

private theorem transversal_subset (h : Valid H) {V : Fin 5 → Type} [∀ i, Fintype (V i)]
    (g : (Σ i, V i) ≃ Fin n) (hit : ∀ E ∈ H, ∀ i, ∃ v, g ⟨i,v⟩ ∈ E) :
    H ⊆ univ.image (fun f : (i : Fin 5) → V i => univ.image (fun i => g ⟨i,f i⟩)) := by
  intro E he
  choose f hf using hit E he
  refine mem_image.mpr ⟨f,mem_univ _,eq_of_subset_of_card_le ?_ ?_⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact hf i
  · rw [card_image_of_injective _ (fun _ _ e => (Sigma.mk.inj (g.injective e)).1)]
    simp [h.1 E he]

theorem balanced_of_colouring (hc : Valid H) (he : H.card = P n) (hn : 5 ≤ n)
    (c : Fin n → Fin 5) (inj : ∀ E ∈ H, Set.InjOn c E) : BalancedFamily H := by
  let V := fun i => {v // c v = i}
  let g : (Σ i, V i) ≃ Fin n := Equiv.sigmaFiberEquiv c
  have hit (E) (hE : E ∈ H) (i : Fin 5) : ∃ v, g ⟨i,v⟩ ∈ E := by
    have hall : E.image c = univ := eq_univ_of_card _ (by
      rw [card_image_of_injOn (inj E hE),hc.1 E hE, Fintype.card_fin])
    obtain ⟨v,hv,cv⟩ := mem_image.mp (hall.symm ▸ mem_univ i : i ∈ E.image c)
    exact ⟨⟨v,cv⟩,hv⟩
  let a := fun i => Fintype.card (V i)
  have sa : ∑ i, a i = n := by
    simpa [a,Fintype.card_sigma] using Fintype.card_congr g
  have pa : P n ≤ ∏ i, a i := by
    have h := (card_le_card (transversal_subset hc g hit)).trans card_image_le
    rw [he, card_univ, Fintype.card_pi] at h
    exact h
  have ha : ∀ i, 0 < a i := by
    intro i
    have hp : 0 < P n := prod_pos fun j _ => by omega
    by_contra! h
    rw [prod_eq_zero (mem_univ i) (Nat.eq_zero_of_le_zero h)] at pa
    omega
  obtain ⟨σ,hσ⟩ := sort_parts a ha sa pa
  let f := fun i => (Fintype.equivFinOfCardEq (α := V (σ i)) (hσ i)).symm
  let g' : (Σ i, Parts n i) ≃ Fin n := (Equiv.sigmaCongr σ f).trans g
  have hit' (E) (hE : E ∈ H) (i : Fin 5) : ∃ v, g' ⟨i,v⟩ ∈ E := by
    obtain ⟨u,hu⟩ := hit E hE (σ i)
    obtain ⟨v,rfl⟩ := (f i).surjective u
    exact ⟨v,hu⟩
  refine ⟨g',eq_of_subset_of_card_le (transversal_subset hc g' hit') ?_⟩
  exact le_of_eq ((BalancedFamily.spec (n := n) ⟨g',rfl⟩).2.trans he.symm)

theorem exact_of_strict (hs : StrictAt n) :
    ex₅ n = P n ∧ ∀ H : Finset (Finset (Fin n)), Valid H →
      H.card ≤ P n ∧ (H.card = P n ↔ BalancedFamily H) := by
  rcases le_total n 5 with hn | hn
  · exact exact_le_five hn
  have hsize := size_of_strict hs
  refine ⟨hsize, fun H hc => ⟨(upper hc).trans_eq hsize, ?_, fun h => h.spec.2⟩⟩
  intro he
  obtain ⟨S,hS,hrep⟩ := representatives hs hc he
  choose r hr ht using hrep
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin 5) by simpa using hS)
  refine balanced_of_colouring hc he hn (fun v => e ⟨r v,hr v⟩) ?_
  intro E hE i hi j hj eq
  have er : r i = r j := congrArg Subtype.val (e.injective eq)
  have h := ht i
  rw [er] at h
  exact Together.trans hs hc he h (ht j).symm E hE hi hj

end CancellativeFive
