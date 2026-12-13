module
/-
Adapted from github.com/jtraverso/counting-steiner-triple-systems,
commit 52fda83, RequestProject/Basic.lean. Apache-2.0; see LICENSE and NOTICE.
Changes: local imports and extraction of the Steiner existence dependency closure.
-/

public import SarvateZhang.Vendor.Defs

/-!
# Basic facts about Steiner triple systems used throughout
-/

@[expose] public section

open Finset

namespace STS

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

lemma mem_mapBlocks_equiv (e : α ≃ β) (B : Finset (Finset α)) (A : Finset β) :
    A ∈ mapBlocks e B ↔ A.image e.symm ∈ B := by
  constructor
  · intro h
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 h
    rw [Finset.image_image]
    simpa using hA'
  · intro h
    refine Finset.mem_image.2 ⟨_, h, ?_⟩
    rw [Finset.image_image]
    simp

lemma isSTS_mapBlocks_equiv (e : α ≃ β) {B : Finset (Finset α)} (hB : IsSTS B) :
    IsSTS (mapBlocks e B) := by
  obtain ⟨h3, hu⟩ := hB
  refine ⟨?_, ?_⟩
  · intro A hA
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hA
    rw [Finset.card_image_of_injective _ e.injective]
    exact h3 _ hA'
  · intro x y hxy
    obtain ⟨A, ⟨hA, hxA, hyA⟩, huniq⟩ := hu (e.symm x) (e.symm y) (by simpa using hxy)
    refine ⟨A.image e, ⟨Finset.mem_image_of_mem _ hA, ?_, ?_⟩, ?_⟩
    · exact Finset.mem_image.2 ⟨_, hxA, by simp⟩
    · exact Finset.mem_image.2 ⟨_, hyA, by simp⟩
    · rintro A' ⟨hA', hx, hy⟩
      rw [mem_mapBlocks_equiv] at hA'
      have := huniq _ ⟨hA', Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hy⟩
      rw [← this, Finset.image_image]
      simp

lemma mapBlocks_symm_mapBlocks (e : α ≃ β) (B : Finset (Finset α)) :
    mapBlocks e.symm (mapBlocks e B) = B := by
  rw [mapBlocks_comp]
  convert mapBlocks_id B
  funext x; simp

lemma mapBlocks_subset_mapBlocks {f : α → β} {B₁ B₂ : Finset (Finset α)} (h : B₁ ⊆ B₂) :
    mapBlocks f B₁ ⊆ mapBlocks f B₂ :=
  Finset.image_subset_image h

/-- The family of blocks on `Fin v` described by a list of triples of natural numbers. -/
def ofTriples (v : ℕ) (L : List (ℕ × ℕ × ℕ)) : Finset (Finset (Fin v)) :=
  (L.map (fun t => Finset.univ.filter
    (fun x : Fin v => x.val = t.1 ∨ x.val = t.2.1 ∨ x.val = t.2.2))).toFinset

end STS
