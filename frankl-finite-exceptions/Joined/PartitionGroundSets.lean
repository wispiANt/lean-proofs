module

public import Joined.PartitionLinkCap
public import Joined.PartitionUnionBound

@[expose] public section

open Finset LastStretch
open scoped BigOperators

namespace WindowCompare

open Window

def partitionUnmap {a : ℕ} (e : Fin a ↪ ℕ) (A : Finset ℕ) : Row a :=
  univ.filter fun i => e i ∈ A

theorem partition_unmap_map {a : ℕ} (e : Fin a ↪ ℕ) (X : Row a) :
    partitionUnmap e (X.map e) = X := by
  ext i
  simp [partitionUnmap]

theorem partition_map_unmap {a : ℕ} {V : Finset ℕ} (hV : V.card = a) {A : Finset ℕ} (hA : A ⊆ V) :
    (partitionUnmap (V.orderEmbOfFin hV).toEmbedding A).map (V.orderEmbOfFin hV).toEmbedding = A := by
  let e := (V.orderEmbOfFin hV).toEmbedding
  have he : (univ : Row a).map e = V := Finset.map_orderEmbOfFin_univ V hV
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hi).2
  · intro hx
    have hxV := hA hx
    rw [← he] at hxV
    obtain ⟨i,hi,hx'⟩ := mem_map.mp hxV
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,hx' ▸ hx⟩,hx'⟩

theorem partition_map_mean {a k : ℕ} {V : Finset ℕ} (hV : V.card = a)
    (f : Finset ℕ → ℝ) :
    avg V k f = expectation (slice a k) (fun X => f (X.map (V.orderEmbOfFin hV).toEmbedding)) := by
  let e := (V.orderEmbOfFin hV).toEmbedding
  have he : (univ : Row a).map e = V := Finset.map_orderEmbOfFin_univ V hV
  rw [avg, expectation, slice, card_powersetCard, card_univ, Fintype.card_fin, hV]
  congr 1
  symm
  refine sum_bij' (fun X _ => X.map e) (fun A _ => partitionUnmap e A) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro X hX
    exact mem_powersetCard.mpr
      ⟨he ▸ map_subset_map.mpr (mem_powersetCard.mp hX).1, (card_map e).trans (mem_powersetCard.mp hX).2⟩
  · intro A hA
    have hz := card_map (s := partitionUnmap e A) e
    rw [partition_map_unmap hV (mem_powersetCard.mp hA).1] at hz
    exact mem_powersetCard.mpr ⟨subset_univ _, hz.symm.trans (mem_powersetCard.mp hA).2⟩
  · exact fun X _ => partition_unmap_map _ X
  · exact fun _ hA => partition_map_unmap hV (mem_powersetCard.mp hA).1

theorem partition_product_map_mean {a b k l : ℕ} {V W : Finset ℕ} (hV : V.card = a) (hW : W.card = b)
    (F : Finset ℕ → Finset ℕ → ℝ) :
    partitionMean V W k l F =
      expectation (productSlice a b k l) (fun P =>
        F (P.1.map (V.orderEmbOfFin hV).toEmbedding) (P.2.map (W.orderEmbOfFin hW).toEmbedding)) := by
  unfold partitionMean
  rw [partition_map_mean hV]
  simp_rw [partition_map_mean hW]
  simp only [expectation, productSlice, sum_product, card_product, Nat.cast_mul]
  rw [← sum_div, div_div, mul_comm]

def PartitionSolved (V W : Finset ℕ) (h k l : ℕ) (F : Finset ℕ → Finset ℕ → ℝ) : Prop :=
  ∃ P Q : Fin h → Finset ℕ,
    (∀ i, P i ⊆ V ∧ (P i).card = k ∧ Q i ⊆ W ∧ (Q i).card = l ∧ F (P i) (Q i) = 0) ∧
    (∀ i j, i ≠ j → Disjoint (P i) (P j) ∧ Disjoint (Q i) (Q j)) ∧
    univ.biUnion P = V ∧ univ.biUnion Q = W

theorem partition_base_ground {V W : Finset ℕ} {h k l : ℕ}
    (hV : V.card = h*k) (hW : W.card = h*l) (F : Finset ℕ → Finset ℕ → ℝ)
    (hF : ∀ A B, F A B = 0 ∨ F A B = 1) (hb : (h : ℝ) * partitionMean V W k l F < 1) :
    PartitionSolved V W h k l F := by
  classical
  let e₁ := (V.orderEmbOfFin hV).toEmbedding
  let e₂ := (W.orderEmbOfFin hW).toEmbedding
  let S := productSlice (h*k) (h*l) k l
  let A := S.filter (fun P => F (P.1.map e₁) (P.2.map e₂) = 0)
  have hmean : density S (· ∉ A) = partitionMean V W k l F := by
    rw [partition_product_map_mean hV hW, expectation, density, ← sum_boole]
    congr 1
    refine sum_congr rfl fun X hX => ?_
    change X ∈ S at hX
    change (if X ∉ A then (1 : ℝ) else 0) = F (X.1.map e₁) (X.2.map e₂)
    rcases hF (X.1.map e₁) (X.2.map e₂) with h | h
    · simp [A,hX,h]
    · simp [A,hX,h]
  obtain ⟨P,hP,hD,hU,hU'⟩ := partition_of_small_expected_misses h k l A (hmean ▸ hb)
  have he₁ : (univ : Row (h*k)).map e₁ = V := Finset.map_orderEmbOfFin_univ V hV
  have he₂ : (univ : Row (h*l)).map e₂ = W := Finset.map_orderEmbOfFin_univ W hW
  refine ⟨fun i => (P i).1.map e₁, fun i => (P i).2.map e₂, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (mem_filter.mp (hP i)).imp mem_product.mp id
    exact ⟨he₁ ▸ map_subset_map.mpr (subset_univ _),
      (card_map _).trans (mem_powersetCard.mp h₁).2,
      he₂ ▸ map_subset_map.mpr (subset_univ _),
      (card_map _).trans (mem_powersetCard.mp h₂).2, h₃⟩
  · intro i j hij
    exact ⟨(disjoint_map e₁).mpr (hD i j hij).1, (disjoint_map e₂).mpr (hD i j hij).2⟩
  · rw [← he₁, ← hU]
    ext x
    simp only [mem_map, mem_biUnion, mem_univ, true_and]
    aesop
  · rw [← he₂, ← hU']
    ext x
    simp only [mem_map, mem_biUnion, mem_univ, true_and]
    aesop

end WindowCompare
