module

public import Joined.BridgeTraceGaussian

@[expose] public section

/-! Every cut inside a terminal interval uses the same Gaussian
innovations and counts along its path (§3.2). -/

namespace Diffuse

def BridgeTraceEntry.atCut (A : BridgeTraceEntry) (j : ℕ) : BridgeTraceEntry :=
  { A with node := { A.node with offset := j-A.node.start } }

def BridgeTraceEntry.data (A : BridgeTraceEntry) : ℕ × ℕ × ℕ × ℝ :=
  (A.node.start,A.node.length,A.count,A.total)

private theorem bridgeTrace_getLast_mem (r : ℕ) (A : BridgeTraceEntry) (w : ℕ → ℝ)
    {B : BridgeTraceEntry} (h : (bridgeTrace r A w).getLast? = some B) :
    B ∈ bridgeTrace r A w := List.mem_of_getLast? h

private theorem child_atCut (A : BridgeTraceEntry) (w : ℕ → ℝ) (j : ℕ)
    (hl : (A.child w).node.start < j)
    (hr : j ≤ (A.child w).node.start+(A.child w).node.length) :
    (A.atCut j).child w = (A.child w).atCut j := by
  by_cases h : A.node.offset ≤ A.node.length/2
  · have h₁ : A.node.start < j := by
      simpa only [BridgeTraceEntry.child,BridgeNode.child,ite_eq_left h] using hl
    have h₂ : j ≤ A.node.start+A.node.length/2 := by
      simpa only [BridgeTraceEntry.child,BridgeNode.child,ite_eq_left h] using hr
    have hj : j-A.node.start ≤ A.node.length/2 := by omega
    simp [BridgeTraceEntry.atCut,BridgeTraceEntry.child,BridgeNode.child,BridgeNode.childCount,
      BridgeNode.childSum,BridgeNode.midpoint,h,hj]
  · have h₁ : A.node.start+A.node.length/2 < j := by
      simpa only [BridgeTraceEntry.child,BridgeNode.child,BridgeNode.midpoint,ite_eq_right h] using hl
    have hj : ¬ j-A.node.start ≤ A.node.length/2 := by omega
    simp [BridgeTraceEntry.atCut,BridgeTraceEntry.child,BridgeNode.child,BridgeNode.childCount,
      BridgeNode.childSum,BridgeNode.midpoint,h,hj,Nat.sub_sub]

/-- Replacing the cut by any other cut in its terminal interval
changes only the offsets in the trace. -/
theorem bridgeTrace_data_constant_on_block (r : ℕ) (A : BridgeTraceEntry) (w : ℕ → ℝ)
    (B : BridgeTraceEntry) (hB : (bridgeTrace r A w).getLast? = some B)
    (j : ℕ) (hl : B.node.start < j) (hr : j ≤ B.node.start+B.node.length) :
    bridgeTrace r (A.atCut j) w = (bridgeTrace r A w).map (fun E => E.atCut j) := by
  induction hlen : A.node.length using Nat.strong_induction_on generalizing A with
  | _ l ih =>
    by_cases h : 2*r ≤ A.node.length ∧ 2 ≤ A.node.length
    · have he : bridgeTrace r A w = A :: bridgeTrace r (A.child w) w := by
        rw [bridgeTrace,dite_eq_left h]
      have he' : bridgeTrace r (A.atCut j) w = A.atCut j :: bridgeTrace r ((A.atCut j).child w) w := by
        have h' : 2*r ≤ (A.atCut j).node.length ∧ 2 ≤ (A.atCut j).node.length := h
        rw [bridgeTrace,dite_eq_left h']
      have hne : bridgeTrace r (A.child w) w ≠ [] := by rw [bridgeTrace]; split <;> simp
      rw [he,List.getLast?_cons_of_ne_nil hne] at hB
      have hmem := bridgeTrace_getLast_mem r (A.child w) w hB
      have ⟨h₀,h₁,_⟩ := bridgeTrace_gaussian_restriction r (A.child w) w B hmem
      have hch := child_atCut A w j (h₀.trans_lt hl) (hr.trans h₁)
      rw [he,he',List.map_cons,hch]
      exact congrArg (List.cons (A.atCut j))
        (ih _ (hlen ▸ A.child_lt w h.2) _ hB rfl)
    · have he : bridgeTrace r A w = [A] := by rw [bridgeTrace,dite_eq_right h]
      have he' : bridgeTrace r (A.atCut j) w = [A.atCut j] := by
        have h' : ¬(2*r ≤ (A.atCut j).node.length ∧ 2 ≤ (A.atCut j).node.length) := h
        rw [bridgeTrace,dite_eq_right h']
      simp [he,he']

end Diffuse
