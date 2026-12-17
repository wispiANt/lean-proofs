module
public import Clique.Transfer
public import Clique.Projection

@[expose] public section
open Finset
namespace Clique

lemma edge_count (n k : ℕ) : Fintype.card (Edge n k) = n.choose k := by
  simp [Edge]

lemma hasSet {t n : ℕ} (h : t ≤ n) : Nonempty (Edge n t) := by
  obtain ⟨A,_,hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := t) (by simpa)
  exact ⟨⟨A,hA⟩⟩

lemma bsize (n k t : ℕ) (A : Edge n t) : (blocks n k t A).card = t.choose k := by
  rw [blocks,block_size,A.property]

theorem sharp {n k t : ℕ} (ht : 4096 ≤ t) (hk : 3 ≤ k) (hkt : k ≤ t - 2)
    (hn : t ≤ n) (F : Finset (Graph n k)) (hF : Intersecting t F) :
    F.card ≤ 2 ^ (n.choose k - t.choose k) ∧
    (F.card = 2 ^ (n.choose k - t.choose k) ↔ Principal t F) := by
  obtain ⟨hlt,he⟩ := endpoint ht hk hkt
  let L := t.choose k
  have hl : 4096 ≤ L := ht.trans hlt.le
  have hN : t ≤ L^8 := hlt.le.trans (Nat.le_self_pow (by decide) L)
  have : Nonempty (Edge (L^8) t) := hasSet hN
  have : Nonempty (Edge n t) := hasSet hn
  obtain ⟨f,hv,hb,hw⟩ := finiteModel (blocks (L^8) k t) L ((t-1).choose (k-1))
    (by omega) (bsize _ _ _) (overlap (by omega) (by omega)) (by rw [edge_count]; exact he)
  obtain ⟨g,hg,hb',hw'⟩ := transfer hl hlt (by omega) (by omega) hn hN f hv hb hw
  have hpair : ∀ G ∈ F, ∀ H ∈ F, ∃ A, blocks n k t A ⊆ G ∩ H := by
    intro G hG H hH
    obtain ⟨A,hA,hs⟩ := hF G hG H hH
    exact ⟨⟨A,hA⟩,hs⟩
  have hs := spectral (blocks n k t) L (bsize _ _ _) F hpair g hg hb' hw'
  rw [edge_count] at hs
  exact ⟨hs.1,hs.2.trans ⟨fun ⟨A,h⟩ => ⟨A.val,A.property,h⟩,
    fun ⟨A,hA,h⟩ => ⟨⟨A,hA⟩,h⟩⟩⟩

theorem eventual (k : ℕ) (hk : 3 ≤ k) :
    ∀ t ≥ max 4096 (k + 2), ∀ n ≥ t, ∀ F : Finset (Graph n k),
      Intersecting t F → F.card ≤ 2 ^ (n.choose k - t.choose k) := by
  intro t ht n hn F hF
  exact (sharp (by omega) hk (by omega) hn F hF).1
end Clique
