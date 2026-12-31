module
public import AsymmetricCovering.Repair
public import Mathlib.Data.Finset.Sum
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Transport the two-part repair to the original coordinate set. -/
@[expose] public section
namespace AsymmetricCovering
open Finset

def joinWord {m k : ℕ} (z : Word m × Word k) : Word (m+k) :=
  (z.1.disjSum z.2).map finSumFinEquiv.toEmbedding

theorem join_surj (m k : ℕ) : Function.Surjective (joinWord (m := m) (k := k)) := by
  intro x
  let u := x.map (finSumFinEquiv (m := m) (n := k)).symm.toEmbedding
  refine ⟨(u.toLeft,u.toRight), ?_⟩
  simp only [joinWord,toLeft_disjSum_toRight]
  ext i
  simp [u]

theorem repaired_le {m k R : ℕ} (C B : Finset (Word m))
    (good : ∀ x ∉ B, ∃ c ∈ C, x ⊆ c ∧ (c \ x).card ≤ R) :
    D (m+k) R ≤ C.card * 2^k + B.card * D k R := by
  obtain ⟨W,hW,hcov⟩ := suffix_repair (k := k) C B good
  refine le_trans (minimum_le (C := W.image joinWord) ?_) (card_image_le.trans hW)
  intro x
  obtain ⟨⟨a,b⟩,rfl⟩ := join_surj m k x
  obtain ⟨z,hz,ha,hb,hd⟩ := hcov a b
  have hh := disjSum_mono ha hb
  have hs : joinWord (a,b) ⊆ joinWord z := map_subset_map.mpr hh
  refine ⟨_,mem_image_of_mem _ hz,hs,?_⟩
  rw [card_sdiff_of_subset hs]
  simp only [joinWord,card_map,card_disjSum]
  rw [card_sdiff_of_subset ha,card_sdiff_of_subset hb] at hd
  omega

end AsymmetricCovering
