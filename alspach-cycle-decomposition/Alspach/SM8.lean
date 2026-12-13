module

public import Alspach.SM8Enum
public import Alspach.SM8Data
public import Alspach.B14Even

@[expose] public section

namespace Alspach.SM8

/-- The graph is complete at odd order and omits the consecutive-pair matching at even order. -/
def target (n : ℕ) : Finset (Sym2 (Fin n)) :=
  if n % 2 = 0 then B14.evenEdges n else completeEdges (Fin n)

set_option maxRecDepth 4096
set_option maxHeartbeats 0

theorem table_complete {n : ℕ} (hn : n ≤ 8) :
    admissibleLists n = (certificates n).map (List.map List.length) := by
  interval_cases n <;> (apply beq_iff_eq.1; decide +kernel)

theorem table_checked {n : ℕ} (hn : n ≤ 8) :
    (certificates n).all (check n (target n)) = true := by
  interval_cases n <;> decide +kernel

/-- Every admissible list occurs, up to ordering, as the lengths of a certified entry. -/
theorem exhaustive {n : ℕ} (hn : n ≤ 8) {M : List ℕ} (hM : IsAdmissible n M) :
    ∃ cs ∈ certificates n, (cs.map List.length).Perm M := by
  obtain ⟨L, hL, hp⟩ := mem_admissibleLists hM
  rw [table_complete hn] at hL
  obtain ⟨cs, hcs, rfl⟩ := List.mem_map.1 hL
  exact ⟨cs, hcs, hp⟩

end Alspach.SM8

namespace Alspach

/-- The full small-order result for both parities, including the empty graphs. -/
theorem smallAdmissible8 {n : ℕ} (hn : n ≤ 8) {M : List ℕ} (hM : IsAdmissible n M) :
    ∃ cs : List (List (Fin n)), IsDecomp (SM8.target n) cs ∧ (cs.map List.length).Perm M := by
  obtain ⟨cs, hcs, hp⟩ := SM8.exhaustive hn hM
  exact ⟨cs, isDecomp_of_check (List.all_eq_true.1 (SM8.table_checked hn) cs hcs), hp⟩

end Alspach
