module

public import FK.Basic
public import EMC.Diagonal

@[expose] public section

open Finset
namespace FK

variable {n k i : ℕ}

/-- The first m points of the ground set, in zero-based indexing. -/
def block (n m : ℕ) := (univ : Finset (Fin n)).filter fun x => x.val < m

theorem card_block {m : ℕ} (h : m ≤ n) : (block n m).card = m := by
  let e : Fin m ↪ Fin n := Fin.castLEEmb h
  have he : block n m = univ.map e := by
    ext x
    simp only [block, mem_filter, mem_univ, true_and, mem_map]
    exact ⟨fun hx => ⟨⟨x.val,hx⟩,rfl⟩, by rintro ⟨a,rfl⟩; exact a.isLt⟩
  simp [he]

def A (n k i : ℕ) := threshold k i (block n (3*i-1))

/-- Right hand side of Frankl–Kupavskii (10), with s = 2. -/
def bound (n k : ℕ) :=
  max (hmSize n k) ((Icc 2 k).sup fun i => (A n k i).card)

theorem A_le_bound (n : ℕ) (hi : 2 ≤ i) (hik : i ≤ k) :
    (A n k i).card ≤ bound n k :=
  le_max_of_le_right (le_sup (f := fun j => (A n k j).card) (mem_Icc.mpr ⟨hi,hik⟩))

theorem clique_eq (n k : ℕ) : A n k k = (block n (3*k-1)).powersetCard k := by
  ext X
  simp only [A, threshold, mem_filter, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨hc,hi⟩
    have he : X ∩ block n (3*k-1) = X :=
      eq_of_subset_of_card_le inter_subset_left (hc.trans_le hi)
    exact ⟨inter_eq_left.mp he, hc⟩
  · rintro ⟨hs,hc⟩
    exact ⟨hc, by rw [inter_eq_left.mpr hs,hc]⟩

theorem clique_le_bound (hk : 2 ≤ k) (hn : 3*k-1 ≤ n) :
    (3*k-1).choose k ≤ bound n k := by
  have h := A_le_bound n hk le_rfl
  rwa [clique_eq, card_powersetCard, card_block hn] at h

theorem diagonal (hk : 2 ≤ k) (hn : n = 3*k)
    {F : Finset (Finset (Fin n))} (h : Admissible k F) : F.card ≤ bound n k :=
  (EMC.diagonal_le hn (by omega) h.uniform h.noThree).trans (clique_le_bound hk (by omega))

end FK
