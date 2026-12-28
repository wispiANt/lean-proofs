module

public import Joined.BridgeTrace

@[expose] public section

/-! Indexing the count trace for the adapted moment calculation. -/

open List

namespace Diffuse

theorem bridgeTrace_ne_nil (r : ℕ) (A : BridgeTraceEntry) (w : ℕ → ℝ) :
    bridgeTrace r A w ≠ [] := by
  rw [bridgeTrace]
  split <;> simp

theorem bridgeTrace_length (r : ℕ) (A : BridgeTraceEntry) (w : ℕ → ℝ) :
    (bridgeTrace r A w).length = (bridgePathNodes r A.node).length+1 := by
  have hn := bridgeTrace_ne_nil r A w
  have h := congrArg List.length (bridgeTrace_nodes r A w)
  simp only [List.length_map,List.length_dropLast] at h
  have hi : 0 < (bridgeTrace r A w).length := List.length_pos_iff.mpr hn
  omega

theorem bridgeTrace_getElem_zero (r : ℕ) (A : BridgeTraceEntry) (w : ℕ → ℝ) :
    (bridgeTrace r A w)[0]'(List.length_pos_iff.mpr (bridgeTrace_ne_nil r A w)) = A := by
  conv_lhs => unfold bridgeTrace
  split <;> rfl

theorem bridgeTrace_getElem_succ (r : ℕ) (A : BridgeTraceEntry) (w : ℕ → ℝ)
    (i : ℕ) (hi : i+1 < (bridgeTrace r A w).length) :
    (bridgeTrace r A w)[i+1] = ((bridgeTrace r A w)[i]'(by omega)).child w := by
  induction hl : A.node.length using Nat.strong_induction_on generalizing A i with
  | _ l ih =>
    by_cases h : 2*r ≤ A.node.length ∧ 2 ≤ A.node.length
    · have he : bridgeTrace r A w = A :: bridgeTrace r (A.child w) w := by
        rw [bridgeTrace,dite_eq_left h]
      rw [he] at hi
      cases i with
      | zero =>
        simp only [he,List.getElem_cons_succ,List.getElem_cons_zero]
        exact bridgeTrace_getElem_zero r (A.child w) w
      | succ j =>
        simp only [he,List.getElem_cons_succ]
        exact ih _ (hl ▸ A.child_lt w h.2) _ j (by simpa using hi) rfl
    · have he : bridgeTrace r A w = [A] := by rw [bridgeTrace,dite_eq_right h]
      rw [he,List.length_singleton] at hi
      omega

/-- The count before each split depends only on the earlier midpoint
coordinates of the deterministic path. -/
theorem bridgeTrace_getElem_count (r : ℕ) (A : BridgeTraceEntry) (w : ℕ → ℝ)
    (i : ℕ) (hi : i < (bridgeTrace r A w).length) :
    ((bridgeTrace r A w)[i]).count = bridgeCountBefore (bridgePathNodes r A.node) A.count w i := by
  induction hl : A.node.length using Nat.strong_induction_on generalizing A i with
  | _ l ih =>
    cases i with
    | zero => rw [bridgeTrace_getElem_zero]; rfl
    | succ j =>
      by_cases h : 2*r ≤ A.node.length ∧ 2 ≤ A.node.length
      · have he : bridgeTrace r A w = A :: bridgeTrace r (A.child w) w := by
          rw [bridgeTrace,dite_eq_left h]
        rw [he] at hi
        simp only [he,List.getElem_cons_succ]
        rw [ih _ (hl ▸ A.child_lt w h.2) _ j (by simpa using hi) rfl]
        have hpath : bridgePathNodes r A.node = A.node :: bridgePathNodes r A.node.child := by
          rw [bridgePathNodes,dite_eq_left h]
        rw [hpath]
        rfl
      · have he : bridgeTrace r A w = [A] := by rw [bridgeTrace,dite_eq_right h]
        rw [he,List.length_singleton] at hi
        omega

theorem bridgeTrace_getElem_node (r : ℕ) (A : BridgeTraceEntry) (w : ℕ → ℝ)
    (i : ℕ) (hi : i < (bridgePathNodes r A.node).length) :
    ((bridgeTrace r A w)[i]'(by rw [bridgeTrace_length]; omega)).node =
      (bridgePathNodes r A.node)[i] := by
  have h := bridgeTrace_nodes r A w
  have hi' : i < ((bridgeTrace r A w).dropLast.map BridgeTraceEntry.node).length := by rwa [h]
  have he := congrArg (fun L : List BridgeNode => L[i]?) h
  rw [List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hi] at he
  exact (by simpa only [List.getElem_map,List.getElem_dropLast] using Option.some.inj he)

end Diffuse
