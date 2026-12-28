module

public import Joined.BridgePathGeometry
public import Joined.BridgeTerminalIntervals

@[expose] public section

/-! The deterministic leaf assigned to each positive cut is one of the
consecutive blocks in the terminal interval partition. -/

namespace Diffuse

def bridgeTerminalNode (r : ℕ) (N : BridgeNode) : BridgeNode :=
  if h : 2*r ≤ N.length ∧ 2 ≤ N.length then bridgeTerminalNode r N.child else N
termination_by N.length
decreasing_by
  unfold BridgeNode.child
  split <;> dsimp <;> omega

private theorem bridge_terminal_cut_geometry (r : ℕ) (N : BridgeNode) (hr : 0 < r)
    (hj : 0 < N.offset ∧ N.offset ≤ N.length) :
    let B := bridgeTerminalNode r N
    ∃ i < (bridgeBlockLengths r N.length).length,
      B.start = N.start + ((bridgeBlockLengths r N.length).take i).sum ∧
      B.start+B.length = N.start + ((bridgeBlockLengths r N.length).take (i+1)).sum ∧
      B.start+B.offset = N.start+N.offset ∧ 0 < B.offset ∧ B.offset ≤ B.length := by
  induction hl : N.length using Nat.strong_induction_on generalizing N with
  | _ l ih =>
    rw [← hl]
    rw [bridgeTerminalNode,bridgeBlockLengths]
    by_cases hs : 2*r ≤ N.length ∧ 2 ≤ N.length
    · rw [dite_eq_left hs,ite_eq_right (show ¬(N.length < 2*r ∨ N.length ≤ 1) by omega)]
      have hlen : N.child.length < N.length := by unfold BridgeNode.child; split <;> dsimp <;> omega
      have hcut : 0 < N.child.offset ∧ N.child.offset ≤ N.child.length := by
        unfold BridgeNode.child
        split <;> dsimp <;> omega
      obtain ⟨i,hi,h₀,h₁,h₂,h₃,h₄⟩ := ih _ (hl ▸ hlen) N.child hcut rfl
      by_cases hb : N.offset ≤ N.length/2
      · have hc : N.child = ⟨N.start,N.length/2,N.offset⟩ := by
          simp [BridgeNode.child,hb]
        rw [hc] at hi h₀ h₁ h₂ h₃ h₄ ⊢
        dsimp only at hi h₀ h₁ h₂
        refine ⟨i,?_,?_,?_,h₂,h₃,h₄⟩
        · rw [List.length_append]; omega
        · rw [List.take_append_of_le_length hi.le]
          exact h₀
        · rw [List.take_append_of_le_length (Nat.succ_le_of_lt hi)]
          exact h₁
      · have hc : N.child = ⟨N.start+N.length/2,N.length-N.length/2,N.offset-N.length/2⟩ := by
          simp [BridgeNode.child,BridgeNode.midpoint,hb]
        rw [hc] at hi h₀ h₁ h₂ h₃ h₄ ⊢
        dsimp only at hi h₀ h₁ h₂
        let L := bridgeBlockLengths r (N.length/2)
        refine ⟨L.length+i,?_,?_,?_,?_,h₃,h₄⟩
        · rw [List.length_append]
          exact Nat.add_lt_add_left hi _
        · rw [List.take_append, List.take_of_length_le (show L.length ≤ L.length+i by omega),
            show L.length+i-L.length = i by omega, List.sum_append,bridgeBlockLengths_sum]
          omega
        · rw [List.take_append, List.take_of_length_le (show L.length ≤ L.length+i+1 by omega),
            show L.length+i+1-L.length = i+1 by omega,List.sum_append,bridgeBlockLengths_sum]
          omega
        · omega
    · rw [dite_eq_right hs,ite_eq_left (show N.length < 2*r ∨ N.length ≤ 1 by omega)]
      exact ⟨0,by simp,by simp,by simp,rfl,hj⟩

theorem bridge_terminal_block_cover (r M j : ℕ) (hr : 0 < r) (hj : 0 < j) (hjM : j ≤ M) :
    let B := bridgeTerminalNode r ⟨0,M,j⟩
    ∃ i < (bridgeBlockLengths r M).length,
      B.start = ((bridgeBlockLengths r M).take i).sum ∧
      B.start+B.length = ((bridgeBlockLengths r M).take (i+1)).sum ∧
      B.start < j ∧ j ≤ B.start+B.length := by
  obtain ⟨i,hi,h₀,h₁,h₂,h₃,h₄⟩ := bridge_terminal_cut_geometry r ⟨0,M,j⟩ hr ⟨hj,hjM⟩
  refine ⟨i,hi,by simpa only [zero_add] using h₀,by simpa only [zero_add] using h₁,?_,?_⟩
  · change (bridgeTerminalNode r ⟨0,M,j⟩).start < j
    dsimp only at h₂
    omega
  · change j ≤ (bridgeTerminalNode r ⟨0,M,j⟩).start+(bridgeTerminalNode r ⟨0,M,j⟩).length
    dsimp only at h₂
    omega

end Diffuse
