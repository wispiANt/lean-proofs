module

public import Mathlib.Data.List.GetD
public import Joined.BridgePathInnovation

@[expose] public section

/-! Propagation of weighted square-root count errors on the sampled trace. -/

open Finset
noncomputable section

namespace Diffuse

def BridgeTraceEntry.countError (E : BridgeTraceEntry) (a : ℝ) : ℝ :=
  Real.sqrt (E.count : ℝ) - Real.sqrt (a*E.node.length)

theorem bridgePathNodes_splits (r : ℕ) (N : BridgeNode) :
    ∀ Q ∈ bridgePathNodes r N, 2*r ≤ Q.length ∧ 2 ≤ Q.length := by
  induction hl : N.length using Nat.strong_induction_on generalizing N with
  | _ l ih =>
    rw [bridgePathNodes]
    by_cases h : 2*r ≤ N.length ∧ 2 ≤ N.length
    · rw [dite_eq_left h]
      intro Q hQ
      rcases List.mem_cons.mp hQ with rfl|hh
      · exact h
      · have hc : N.child.length < l := by
          unfold BridgeNode.child
          split <;> dsimp <;> omega
        exact ih _ hc N.child rfl Q hh
    · simp [h]

theorem bridge_trace_energy_uniform (r : ℕ) (A : BridgeTraceEntry) (a : ℝ) (ha : 0 ≤ a)
    (hroot : A.countError a = 0) (weight : ℕ → ℝ)
    (hw : ∀ i < (bridgePathNodes r A.node).length, 0 ≤ weight i ∧ weight i ≤ 1) :
    let n := (bridgePathNodes r A.node).length
    ∃ v : ℕ → ℝ, (∀ i < n, 0 ≤ v i ∧ v i ≤ 9) ∧
      (∑ i ∈ range n, v i) ≤ 9 * ∑ i ∈ range n, weight i ∧
      ∀ w : ℕ → ℝ,
        (∑ i ∈ range n, weight i * (((bridgeTrace r A w).getD (i+1) A).countError a)^2) ≤
          4 * ∑ i ∈ range n, v i * bridgePathInnovation r A i w := by
  let n := (bridgePathNodes r A.node).length
  obtain ⟨v,hv,hs,he⟩ := bridge_path_energy_uniform n weight hw
  refine ⟨v,hv,hs,fun w => ?_⟩
  let E (i : ℕ) := (bridgeTrace r A w).getD i A
  let T (i : ℕ) := (E i).countError a
  let ρ (i : ℕ) := Real.sqrt ((E (i+1)).node.length/(E i).node.length : ℝ)
  let ξ (i : ℕ) := Real.sqrt ((E (i+1)).count : ℝ) -
    Real.sqrt ((E i).count*(E (i+1)).node.length/(E i).node.length : ℝ)
  have hlen : (bridgeTrace r A w).length = n+1 := bridgeTrace_length r A w
  have hE (i : ℕ) (hi : i < n+1) : E i = (bridgeTrace r A w)[i]'(hlen ▸ hi) := by
    exact List.getD_eq_getElem _ _ _
  have hnext (i : ℕ) (hi : i < n) : E (i+1) = (E i).child w := by
    rw [hE (i+1) (by omega),hE i (by omega)]
    exact bridgeTrace_getElem_succ r A w i _
  have hnode (i : ℕ) (hi : i < n) : (E i).node = (bridgePathNodes r A.node)[i]'hi := by
    rw [hE i (by omega)]
    exact bridgeTrace_getElem_node r A w i hi
  have hcount (i : ℕ) (hi : i < n) : (E i).count =
      bridgeCountBefore (bridgePathNodes r A.node) A.count w i := by
    rw [hE i (by omega)]
    exact bridgeTrace_getElem_count r A w i _
  have hl (i : ℕ) (hi : i < n) : 2*r ≤ (E i).node.length ∧ 2 ≤ (E i).node.length := by
    rw [hnode i hi]
    exact bridgePathNodes_splits r A.node _ (List.getElem_mem hi)
  have hρ (i : ℕ) (hi : i < n) : ρ i^2 ≤ 2/3 := by
    have hl₀ : (0:ℝ) < (E i).node.length := by exact_mod_cast (show 0 < (E i).node.length from by have := (hl i hi).2; omega)
    unfold ρ
    rw [Real.sq_sqrt (by positivity),div_le_iff₀ hl₀]
    obtain ⟨_,_,_,hL,_,hR⟩ := bridge_balanced_child_lengths (hl i hi).2 (hl i hi).1
    rw [hnext i hi]
    have hh : 3*((E i).child w).node.length ≤ 2*(E i).node.length := by
      unfold BridgeTraceEntry.child BridgeNode.child
      split <;> assumption
    have hh' : (3:ℝ)*((E i).child w).node.length ≤ 2*(E i).node.length := by exact_mod_cast hh
    linarith
  have hT : T 0 = 0 := by
    unfold T
    rw [hE 0 (by omega),bridgeTrace_getElem_zero]
    exact hroot
  have hrec (i : ℕ) (hi : i < n) : T (i+1) = ρ i*T i+ξ i :=
    bridge_count_innovation_identity _ _ _ _ a
      (by exact_mod_cast (show 0 < (E i).node.length from by have := (hl i hi).2; omega))
      (by positivity) (by positivity) ha
  have hξ (i : ℕ) (hi : i < n) : ξ i^2 = bridgePathInnovation r A i w := by
    have hi' : i < (bridgePathNodes r A.node).length := hi
    unfold ξ bridgePathInnovation
    simp only [dite_eq_left hi']
    rw [hnext i hi]
    unfold BridgeTraceEntry.child
    dsimp only
    rw [hnode i hi,hcount i hi]
  have hsum := he ρ T ξ hρ hT hrec
  convert hsum using 2
  apply sum_congr rfl
  intro i hi
  rw [hξ i (mem_range.mp hi)]

end Diffuse
