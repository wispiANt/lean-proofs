module

public import Alspach.Check
public import Alspach.Lists

@[expose] public section

namespace Alspach.B14

/-- The endpoints lie in different consecutive pairs. -/
def differentPair (n : ℕ) : Sym2 (Fin n) → Bool :=
  Sym2.lift ⟨fun a b => decide (a.val / 2 ≠ b.val / 2), fun a b => by
    dsimp only
    by_cases h : a.val / 2 = b.val / 2
    · simp [h]
    · simp [h, Ne.symm h]⟩

/-- For even order, the complete graph with the fixed matching `{2i, 2i+1}` removed. -/
def evenEdges (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (completeEdges (Fin n)).filter (fun e => differentPair n e = true)

@[simp] theorem mk_mem_evenEdges {n : ℕ} (a b : Fin n) :
    s(a, b) ∈ evenEdges n ↔ a.val / 2 ≠ b.val / 2 := by
  rw [evenEdges, Finset.mem_filter, mem_completeEdges, Sym2.mk_isDiag_iff]
  change a ≠ b ∧ decide (a.val / 2 ≠ b.val / 2) = true ↔ _
  rw [decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨fun e => h (congrArg (fun v : Fin n => v.val / 2) e), h⟩⟩

end Alspach.B14
