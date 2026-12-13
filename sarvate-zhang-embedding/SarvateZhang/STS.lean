module

public import SarvateZhang.Transport
public import SarvateZhang.Vendor.Construction

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace SarvateZhang

/-- A simple Steiner system gives a multiset design, using each block once. -/
theorem isBIBD_of_isSTS {v : ℕ} {S : Finset (Finset (Fin v))} (h : STS.IsSTS S) :
    IsBIBD v 1 S.val := by
  obtain ⟨hcard, hpair⟩ := h
  refine ⟨isTripleSystem_iff_mem.mpr (fun T hT => hcard T hT), ?_⟩
  intro x y hxy
  unfold pairMultiplicity
  rw [← Finset.filter_val]
  change (S.filter (fun T => x ∈ T ∧ y ∈ T)).card = 1
  rw [Finset.card_eq_one_iff_existsUnique]
  simpa only [Finset.mem_filter] using hpair x y hxy

/-- Steiner existence in the index-one multiset formulation. -/
theorem sts_exists {v : ℕ} (hv : v % 6 = 1 ∨ v % 6 = 3) :
    ∃ S : Blocks (Fin v), IsBIBD v 1 S := by
  obtain ⟨S, hS⟩ := (STS.sts_exists_iff v (by omega)).2 hv
  exact ⟨S.val, isBIBD_of_isSTS hS⟩

#print axioms isBIBD_of_isSTS
#print axioms sts_exists

end SarvateZhang
