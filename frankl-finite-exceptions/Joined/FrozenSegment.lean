module

public import Joined.PairCutoffLaws

@[expose] public section

open Finset Window

namespace WindowRanks

/-- Reading a block that fits in a frozen prefix gives the same row
as reading the block directly on the full order. -/
theorem ordered_segment_frozen_prefix {m n k : ℕ} (e : Fin m ↪ Fin n)
    (o : Equiv.Perm (Fin m)) (s l : ℕ) (hk : k ≤ m) (hfit : s+l ≤ k) :
    orderedSegment ((Fin.castLEEmb hk).trans (o.toEmbedding.trans e)) (Equiv.refl (Fin k)) s l =
      orderedSegment e o s l := by
  unfold orderedSegment
  rw [Equiv.refl_toEmbedding,Function.Embedding.refl_trans, ← map_map]
  congr 1
  ext x
  simp only [mem_map,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x.val,by omega⟩,hx,Fin.ext rfl⟩

/-- Each of the two children has full-size prefixes on a frozen
aggregate when the split offset lies in the feasible clipped range. -/
theorem frozen_split_lengths (K g M : ℕ) (L z i : ℤ)
    (hK : M ≤ K) (hg : L ≤ (g : ℤ))
    (hi₁ : max (-(M : ℤ)) (z-L) ≤ i)
    (hi₂ : i ≤ min L (z+M)) :
    let A := ((K : ℤ)+i).toNat
    let B := ((K : ℤ)+z-i).toNat
    let C := ((g : ℤ)-i).toNat
    let D := ((g : ℤ)-z+i).toNat
    A+B = (2*(K : ℤ)+z).toNat ∧ C+D = (2*(g : ℤ)-z).toNat := by
  have h₁ : 0 ≤ (K : ℤ)+i := by omega
  have h₂ : 0 ≤ (K : ℤ)+z-i := by omega
  have h₃ : 0 ≤ (g : ℤ)-i := by omega
  have h₄ : 0 ≤ (g : ℤ)-z+i := by omega
  have hI := Int.toNat_of_nonneg h₁
  have hJ := Int.toNat_of_nonneg h₂
  have hU := Int.toNat_of_nonneg h₃
  have hV := Int.toNat_of_nonneg h₄
  dsimp only
  omega

end WindowRanks
