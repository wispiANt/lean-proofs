module
public import AsymmetricCovering.Definitions

public section
namespace AsymmetricCovering
open Finset

theorem full_cover (n R : ℕ) : Covers R (univ : Finset (Word n)) := by
  intro x
  exact ⟨x, mem_univ _, Subset.rfl, by simp⟩

theorem minimum_exists (n R : ℕ) :
    ∃ C : Finset (Word n), Covers R C ∧ C.card = D n R := by
  let s := {k : ℕ | ∃ C : Finset (Word n), Covers R C ∧ C.card = k}
  have h : s.Nonempty := ⟨_, _, full_cover n R, rfl⟩
  exact Nat.sInf_mem h

theorem minimum_le {n R : ℕ} {C : Finset (Word n)} (h : Covers R C) : D n R ≤ C.card :=
  Nat.sInf_le (s := {k : ℕ | ∃ C : Finset (Word n), Covers R C ∧ C.card = k}) ⟨C, h, rfl⟩

theorem top_mem {n R : ℕ} {C : Finset (Word n)} (h : Covers R C) :
    (univ : Word n) ∈ C := by
  obtain ⟨c, hc, hs, _⟩ := h univ
  rwa [← Subset.antisymm hs (subset_univ c)] at hc

end AsymmetricCovering
