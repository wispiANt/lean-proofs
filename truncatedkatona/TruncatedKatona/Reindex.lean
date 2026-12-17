module
public import TruncatedKatona.Exchange
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

open Finset
namespace Exchange
variable {n : ℕ}

/-- Pull a tail family back to the Boolean cube on the subtype T. -/
theorem reindex (T : Finset (Fin n)) (W : Finset (Finset (Fin n))) (L : ℕ)
    (P : ℕ → ℕ → Prop) (hw : W.Nonempty) (ht : W ⊆ T.powerset)
    (hr : ∀ X ∈ W, X.card ≤ L)
    (hp : ∀ X ∈ W, ∃ Y ∈ W, Disjoint X Y)
    (hc : ∀ X ∈ W, ∀ Y ∈ W, ∀ Z : Finset (Fin n), X ⊆ Z → Z ⊆ T \ Y → Z.card ≤ L → Z ∈ W)
    (gain : ∀ U : Finset (Finset ↥T), U.Nonempty →
      (∀ X ∈ U, X.card ≤ L) →
      (∀ X ∈ U, ∃ Y ∈ U, Disjoint X Y) →
      (∀ X ∈ U, ∀ Y ∈ U, ∀ Z : Finset ↥T, X ⊆ Z → Z ⊆ Yᶜ → Z.card ≤ L → Z ∈ U) →
      ∃ H, H ⊆ U ∧ Meets H ∧ P U.card H.card) :
    ∃ H, H ⊆ W ∧ Meets H ∧ P W.card H.card := by
  let e : ↥T ↪ Fin n := Function.Embedding.subtype _
  let E : Finset ↥T ↪ Finset (Fin n) := ⟨Finset.map e, Finset.map_injective e⟩
  let U := (univ : Finset (Finset ↥T)).filter (fun X => X.map e ∈ W)
  have mem (X : Finset ↥T) : X ∈ U ↔ X.map e ∈ W := by simp [U]
  have liftW (Y : Finset (Fin n)) (hy : Y ∈ W) : ∃ X ∈ U, X.map e = Y := by
    let X := (univ : Finset ↥T).filter fun i => i.val ∈ Y
    have he : X.map e = Y := by
      ext i
      constructor
      · intro hi
        obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
        exact (mem_filter.mp hj).2
      · intro hi
        exact mem_map.mpr ⟨⟨i, mem_powerset.mp (ht hy) hi⟩, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
    exact ⟨X, (mem X).mpr (he.symm ▸ hy), he⟩
  have hW : U.map E = W := by
    ext Y
    constructor
    · intro hy
      obtain ⟨X,hx,rfl⟩ := mem_map.mp hy
      exact (mem X).mp hx
    · intro hy
      exact mem_map.mpr (liftW Y hy)
  have hu : U.Nonempty := by
    obtain ⟨Y,hy⟩ := hw
    obtain ⟨X,hx,_⟩ := liftW Y hy
    exact ⟨X,hx⟩
  have ur (X : Finset ↥T) (hx : X ∈ U) : X.card ≤ L := by
    simpa only [card_map] using hr _ ((mem X).mp hx)
  have up (X : Finset ↥T) (hx : X ∈ U) : ∃ Y ∈ U, Disjoint X Y := by
    obtain ⟨Y,hy,hd⟩ := hp _ ((mem X).mp hx)
    obtain ⟨Y',hy',rfl⟩ := liftW Y hy
    exact ⟨Y',hy',(disjoint_map e).mp hd⟩
  have uc : ∀ X ∈ U, ∀ Y ∈ U, ∀ Z : Finset ↥T, X ⊆ Z → Z ⊆ Yᶜ → Z.card ≤ L → Z ∈ U := by
    intro X hx Y hy Z hxz hzy hz
    apply (mem Z).mpr
    apply hc _ ((mem X).mp hx) _ ((mem Y).mp hy) _ (map_subset_map.mpr hxz)
    · intro i hi
      have hd := (disjoint_map e).mpr (subset_compl_iff_disjoint_right.mp hzy)
      refine mem_sdiff.mpr ⟨?_, disjoint_left.mp hd hi⟩
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact j.property
    · simpa using hz
  obtain ⟨H,hh,hm,hg⟩ := gain U hu ur up uc
  refine ⟨H.map E, ?_, ?_, ?_⟩
  · rw [← hW]
    exact map_subset_map.mpr hh
  · intro X hx Y hy
    obtain ⟨X',hx',rfl⟩ := mem_map.mp hx
    obtain ⟨Y',hy',rfl⟩ := mem_map.mp hy
    exact fun hd => hm _ hx' _ hy' ((disjoint_map e).mp hd)
  · rw [← hW, card_map, card_map]
    exact hg

end Exchange
