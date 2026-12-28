module

public import Joined.Location.EmbeddingLaw
public import Joined.Location.EmbeddingPrefix

@[expose] public section

namespace Window.Location

open Finset

noncomputable section

/-- The labels of a row in the increasing enumeration of a retained set. -/
def compression {L n : ℕ} (I : Row L) (hI : I.card = n) (X : Row L) : Row n :=
  Finset.univ.filter fun z => I.orderEmbOfFin hI z ∈ X

theorem compression_map {L n : ℕ} (I : Row L) (hI : I.card = n) (Y : Row n) :
    compression I hI (Y.map (I.orderEmbOfFin hI).toEmbedding) = Y := by
  ext z
  simp [compression, Finset.mem_map]

theorem map_compression {L n : ℕ} (I : Row L) (hI : I.card = n) (X : Row L)
    (hX : X ⊆ I) :
    (compression I hI X).map (I.orderEmbOfFin hI).toEmbedding = X := by
  ext z
  constructor
  · rintro h
    obtain ⟨y, hy, rfl⟩ := mem_map.mp h
    exact (mem_filter.mp hy).2
  · intro hz
    have hz' : z ∈ (Finset.univ : Row n).map (I.orderEmbOfFin hI).toEmbedding := by
      rw [map_orderEmbOfFin_univ]
      exact hX hz
    obtain ⟨y, _, rfl⟩ := mem_map.mp hz'
    exact mem_map.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩

/-- Uniform deletion of zeros, using a uniform retained set conditioned
to contain the whole row. -/
def deletionTest {L n : ℕ} (d : ℕ) (f : Test n) : Test L :=
  fun X => (∑ I ∈ (slice L n).filter (fun I => X ⊆ I),
    if hI : I.card = n then f (compression I hI X) else 0) / ((L-d).choose (n-d) : ℝ)

theorem deletion_test_mean {L n d : ℕ} (hd : d ≤ n) (hn : n ≤ L) (f : Test n) :
    expectation (slice L d) (deletionTest d f) = expectation (slice n d) f := by
  let test (I X : Row L) := if hI : I.card = n then f (compression I hI X) else 0
  have h := retained_labels_joint_law (Finset.univ : Row L) d n hd test
  simp only [card_univ,Fintype.card_fin] at h
  have hMean : expectation (slice L d) (deletionTest d f) =
      (∑ X ∈ slice L d, ∑ I ∈ (slice L n).filter (fun I => X ⊆ I), test I X) /
        ((L.choose d : ℝ)*(L-d).choose (n-d)) := by
    unfold expectation deletionTest
    rw [← sum_div, div_div, mul_comm, slice, card_powersetCard, card_univ, Fintype.card_fin]
  rw [hMean]
  change (∑ X ∈ (Finset.univ : Row L).powersetCard d,
    ∑ I ∈ ((Finset.univ : Row L).powersetCard n).filter (fun I => X ⊆ I), test I X) / _ = _
  rw [← h]
  have hconst (I : Row L) (hI : I ∈ slice L n) : (∑ X ∈ I.powersetCard d, test I X) =
      ∑ X ∈ slice n d, f X := by
    have hn' := (mem_powersetCard.mp hI).2
    have hmap : I.powersetCard d =
        (slice n d).map (Finset.mapEmbedding (I.orderEmbOfFin hn').toEmbedding).toEmbedding := by
      conv_lhs => rw [← map_orderEmbOfFin_univ I hn']
      rw [Finset.powersetCard_map]
      rfl
    rw [hmap, sum_map]
    apply sum_congr rfl
    intro X _
    simp only [test,dite_eq_left hn']
    exact congrArg f (compression_map I hn' X)
  change (∑ I ∈ slice L n, ∑ X ∈ I.powersetCard d, test I X) / _ = _
  rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
  unfold expectation
  have hL : (L.choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  have hd' : (n.choose d : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hd).ne'
  simp only [slice,card_powersetCard,card_univ,Fintype.card_fin]
  field_simp

end
end Window.Location
