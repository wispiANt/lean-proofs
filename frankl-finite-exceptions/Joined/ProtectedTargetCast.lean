module

public import Joined.PairPoolEncoding
public import Joined.ProtectedTargetRows

@[expose] public section

open Finset Window

namespace WindowRanks

/-- Move a protected-label experiment into an existing right coordinate
whose size is given by an equality. -/
def protectedPairTo {m n N : ℕ} (h : n+1 = N) (y : Fin N) (tagged : Bool) :
    RowPair m n ↪ RowPair m N :=
  (protectedPair (h.symm ▸ y) tagged).trans
    (Equiv.cast (congrArg (RowPair m) h)).toEmbedding

theorem protectedPairTo_mem_label {m n N : ℕ} (h : n+1 = N) (y : Fin N)
    (tagged : Bool) (X : RowPair m n) :
    y ∈ (protectedPairTo h y tagged X).2 ↔ tagged = true := by
  subst N
  change y ∈ protectedRight y tagged X.2 ↔ tagged = true
  cases tagged <;> simp [protectedRight,mem_map]

theorem protectedPairTo_card {m n N : ℕ} (h : n+1 = N) (y : Fin N)
    (tagged : Bool) (X : RowPair m n) :
    (protectedPairTo h y tagged X).1.card = X.1.card ∧
    (protectedPairTo h y tagged X).2.card = X.2.card + tagged.toNat := by
  subst N
  change X.1.card = X.1.card ∧ (protectedRight y tagged X.2).card = X.2.card+tagged.toNat
  have he : y ∉ X.2.map y.succAboveEmb := by simp [mem_map]
  cases tagged <;> simp [protectedRight,he]

theorem protectedPairTo_slice {m n N k l : ℕ} (h : n+1 = N) (y : Fin N) (tagged : Bool) :
    (productSlice m n k l).map (protectedPairTo h y tagged) =
      (productSlice m N k (l+tagged.toNat)).filter (fun X => y ∈ X.2 ↔ tagged = true) := by
  subst N
  exact protected_slice_map y tagged

theorem protectedPairTo_complement_density {m n N k l : ℕ}
    (h : n+1 = N) (y : Fin N) (tagged : Bool)
    (X : RowPair m n) (D : Finset (RowPair m N)) :
    let Q := productSlice m n k l
    let C := (productSlice m N k (l+tagged.toNat)).filter (fun Y => y ∈ Y.2 ↔ tagged = true)
    density (Q.filter (PartDisjoint X))
      (fun Y => Y ∉ Q.filter (fun Z => protectedPairTo h y tagged Z ∈ D)) =
    density (C.filter (PartDisjoint (protectedPairTo h y false X))) (· ∉ D) := by
  subst N
  exact protected_complement_density y tagged X D

/-- Full-ground reference for the two protected complement draws. -/
theorem protectedPairTo_reference_density {m n N k l : ℕ}
    (h : n+1 = N) (y : Fin N) (tagged : Bool) (D : Finset (RowPair m N)) :
    let Q := productSlice m n k l
    let C := (productSlice m N k (l+tagged.toNat)).filter (fun Y => y ∈ Y.2 ↔ tagged = true)
    density Q (fun Y => Y ∉ Q.filter (fun Z => protectedPairTo h y tagged Z ∈ D)) =
      density C (· ∉ D) := by
  classical
  intro Q C
  have hm : C = Q.map (protectedPairTo h y tagged) := (protectedPairTo_slice h y tagged).symm
  rw [hm]
  unfold density
  rw [filter_map,card_map,card_map]
  have he : Q.filter (fun Y => Y ∉ Q.filter (fun Z => protectedPairTo h y tagged Z ∈ D)) =
      Q.filter (((· ∉ D)) ∘ protectedPairTo h y tagged) := by
    apply filter_congr
    intro X hX
    simp [hX]
  rw [he]

theorem protectedPairTo_union {m n N h : ℕ} (hN : n+1 = N) (y : Fin N)
    (X : Fin h → RowPair m n) :
    protectedPairTo hN y false (pairTargetUnion X) =
      pairTargetUnion (fun i => protectedPairTo hN y false (X i)) := by
  subst N
  apply Prod.ext
  · rfl
  · change (univ.biUnion (fun i => (X i).2)).map y.succAboveEmb =
      univ.biUnion (fun i => (X i).2.map y.succAboveEmb)
    ext z
    simp only [mem_map,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨w,⟨i,hi⟩,rfl⟩
      exact ⟨i,w,hi,rfl⟩
    · rintro ⟨i,w,hi,rfl⟩
      exact ⟨w,⟨i,hi⟩,rfl⟩

theorem protectedPairTo_loss {m n N : ℕ} (hN : n+1 = N) (y : Fin N)
    (X Z : RowPair m n) :
    ((protectedPairTo hN y false X).1 \ (protectedPairTo hN y false Z).1).card =
      (X.1 \ Z.1).card ∧
    ((protectedPairTo hN y false X).2 \ (protectedPairTo hN y false Z).2).card =
      (X.2 \ Z.2).card := by
  subst N
  refine ⟨rfl,?_⟩
  change (X.2.map y.succAboveEmb \ Z.2.map y.succAboveEmb).card = (X.2 \ Z.2).card
  rw [← Finset.map_sdiff,card_map]

end WindowRanks
