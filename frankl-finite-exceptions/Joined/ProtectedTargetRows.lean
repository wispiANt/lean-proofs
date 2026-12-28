module

public import Mathlib.Data.Fin.SuccPred
public import Joined.ConditionalRegularity

@[expose] public section

open Finset Window

namespace WindowRanks

/-- Embedding for rows on the ground set with a protected label removed.
For a tagged draw the same label is reinserted after drawing the rest. -/
def protectedRight {n : ℕ} (y : Fin (n+1)) (tagged : Bool) :
    Row n ↪ Row (n+1) where
  toFun X := if tagged then insert y (X.map y.succAboveEmb) else X.map y.succAboveEmb
  inj' := by
    intro X Y h
    cases tagged
    · exact map_injective _ h
    · apply map_injective y.succAboveEmb
      have hx : y ∉ X.map y.succAboveEmb := by simp [mem_map]
      have hy : y ∉ Y.map y.succAboveEmb := by simp [mem_map]
      simpa [hx,hy] using congrArg (fun S : Row (n+1) => S.erase y) h

def protectedPair {m n : ℕ} (y : Fin (n+1)) (tagged : Bool) :
    RowPair m n ↪ RowPair m (n+1) := (Function.Embedding.refl _).prodMap (protectedRight y tagged)

private theorem protected_right_disjoint {n : ℕ} (y : Fin (n+1)) (tagged : Bool)
    (X Y : Row n) :
    Disjoint (protectedRight y false X) (protectedRight y tagged Y) ↔ Disjoint X Y := by
  have hy : y ∉ X.map y.succAboveEmb := by simp [mem_map]
  cases tagged <;> simp [protectedRight,hy]

/-- Tagging the second sample preserves disjointness because the targets
avoid the protected label. -/
theorem protected_pair_disjoint {m n : ℕ} (y : Fin (n+1)) (tagged : Bool)
    (X Y : RowPair m n) :
    PartDisjoint (protectedPair y false X) (protectedPair y tagged Y) ↔ PartDisjoint X Y := by
  change (Disjoint X.1 Y.1 ∧ Disjoint (protectedRight y false X.2)
    (protectedRight y tagged Y.2)) ↔ Disjoint X.1 Y.1 ∧ Disjoint X.2 Y.2
  rw [protected_right_disjoint]

/-- The reduced slice maps exactly to the specified link or avoidance
slice. The statement includes the size-zero link convention. -/
theorem protected_slice_map {m n k l : ℕ} (y : Fin (n+1)) (tagged : Bool) :
    (productSlice m n k l).map (protectedPair y tagged) =
      (productSlice m (n+1) k (l+tagged.toNat)).filter
        (fun Y => (y ∈ Y.2 ↔ tagged = true)) := by
  classical
  have huniv : (univ : Row n).map y.succAboveEmb = (univ : Row (n+1)).erase y := by
    ext x
    simp [mem_map, Fin.exists_succAbove_eq_iff]
  have hs : (slice n l).map (mapEmbedding y.succAboveEmb).toEmbedding =
      ((univ : Row (n+1)).erase y).powersetCard l := by
    unfold slice
    rw [← powersetCard_map,huniv]
  ext X
  rcases X with ⟨A,B⟩
  simp only [mem_map,mem_filter,productSlice,mem_product,Prod.exists,protectedPair,
    Function.Embedding.coe_prodMap,Function.Embedding.refl_apply,Prod.map_apply,Prod.mk.injEq]
  constructor
  · rintro ⟨C,D,⟨hC,hD⟩,rfl,rfl⟩
    have hne : y ∉ D.map y.succAboveEmb := by simp [mem_map]
    have hcard := (mem_powersetCard.mp hD).2
    cases tagged
    · exact ⟨⟨hC,mem_powersetCard.mpr ⟨subset_univ _,by simpa [protectedRight] using hcard⟩⟩,
        by simpa [protectedRight] using hne⟩
    · exact ⟨⟨hC,mem_powersetCard.mpr ⟨subset_univ _,by simp [protectedRight,hne,hcard]⟩⟩,
        by simp [protectedRight]⟩
  · rintro ⟨⟨hA,hB⟩,hy⟩
    cases tagged
    · have hn : y ∉ B := by simpa using hy
      have h : B ∈ ((univ : Row (n+1)).erase y).powersetCard l :=
        mem_powersetCard.mpr ⟨fun x hx => mem_erase.mpr ⟨fun he => hn (he ▸ hx),mem_univ _⟩,
          by simpa using (mem_powersetCard.mp hB).2⟩
      rw [← hs] at h
      obtain ⟨D,hD,hEq⟩ := mem_map.mp h
      exact ⟨A,D,⟨hA,hD⟩,rfl,hEq⟩
    · have hp : y ∈ B := by simpa using hy
      have h : B.erase y ∈ ((univ : Row (n+1)).erase y).powersetCard l := by
        refine mem_powersetCard.mpr ⟨erase_subset_erase _ (subset_univ _),?_⟩
        have hc := card_erase_add_one hp
        simp only [Bool.toNat_true] at hB
        have hbc := (mem_powersetCard.mp hB).2
        omega
      rw [← hs] at h
      obtain ⟨D,hD,hEq⟩ := mem_map.mp h
      exact ⟨A,D,⟨hA,hD⟩,rfl,by
        change insert y (D.map y.succAboveEmb) = B
        rw [show D.map y.succAboveEmb = B.erase y from hEq,insert_erase hp]⟩

/-- Pull back an actual test while preserving the exact complement link,
including for an empty tagged slice. -/
theorem protected_complement_density {m n k l : ℕ} (y : Fin (n+1))
    (tagged : Bool) (X : RowPair m n) (D : Finset (RowPair m (n+1))) :
    let Q := productSlice m n k l
    let C := (productSlice m (n+1) k (l+tagged.toNat)).filter
      (fun Y => y ∈ Y.2 ↔ tagged = true)
    density (Q.filter (PartDisjoint X))
      (fun Y => Y ∉ Q.filter (fun Z => protectedPair y tagged Z ∈ D)) =
    density (C.filter (PartDisjoint (protectedPair y false X))) (· ∉ D) := by
  classical
  intro Q C
  have h : C = Q.map (protectedPair y tagged) := (protected_slice_map y tagged).symm
  rw [h, filter_map]
  change _ = density ((Q.filter (fun Y =>
    PartDisjoint (protectedPair y false X) (protectedPair y tagged Y))).map
    (protectedPair y tagged)) (· ∉ D)
  simp_rw [protected_pair_disjoint]
  unfold density
  rw [filter_map,card_map,card_map]
  have he : (Q.filter (PartDisjoint X)).filter
      (fun Y => Y ∉ Q.filter (fun Z => protectedPair y tagged Z ∈ D)) =
      (Q.filter (PartDisjoint X)).filter (fun Y => protectedPair y tagged Y ∉ D) := by
    apply filter_congr
    intro z hz
    simp [mem_filter.mp hz |>.1]
  simpa only [Function.comp_apply] using congrArg
    (fun T : Finset (RowPair m n) => (T.card : ℝ) / (Q.filter (PartDisjoint X)).card) he

end WindowRanks
