module

public import Joined.BridgeBlockCover
public import Joined.BridgeGaussianBlock
public import Joined.BridgeRawCoordinates
public import Joined.BridgeTraceBlock

@[expose] public section

/-! The terminal trace residual is an increment of the same Gaussian
vector used in the recursive coupling. -/

open Finset

noncomputable section

namespace Diffuse

theorem bridgeTrace_terminal_node (r : ℕ) (A : BridgeTraceEntry) (w : ℕ → ℝ) (B : BridgeTraceEntry)
    (hB : (bridgeTrace r A w).getLast? = some B) :
    B.node = bridgeTerminalNode r A.node := by
  induction hl : A.node.length using Nat.strong_induction_on generalizing A with
  | _ l ih =>
    by_cases h : 2*r ≤ A.node.length ∧ 2 ≤ A.node.length
    · have hn : bridgeTrace r (A.child w) w ≠ [] := by rw [bridgeTrace]; split <;> simp
      rw [bridgeTrace,dite_eq_left h,List.getLast?_cons_of_ne_nil hn] at hB
      rw [bridgeTerminalNode,dite_eq_left h]
      exact ih _ (hl ▸ A.child_lt w h.2) (A.child w) hB rfl
    · rw [bridgeTrace,dite_eq_right h] at hB
      simp only [List.getLast?_singleton,Option.some.injEq] at hB
      rw [bridgeTerminalNode,dite_eq_right h,← hB]

theorem bridge_raw_block_partial (M α i : ℕ) (hM : 1 ≤ M) (hi : α+i ≤ M) (w : ℕ → ℝ) :
    bridgeBlockPartial (bridgeGaussianVector M hM w) α i =
      gsum M 0 (Real.sqrt M*w 0) (α+i) w - gsum M 0 (Real.sqrt M*w 0) α w := by
  let x : Vec M := WithLp.toLp 2 (fun j : Fin M => w j.val)
  let z := ext0 x.ofLp
  have hz (j : ℕ) (hj : j < M) : z j = w j := by simp [z,x,ext0,hj]
  have he : bridgeBlockPartial (bridgeGaussianVector M hM w) α i =
      ∑ j ∈ range i, nvec x.ofLp (α+j) := by
    apply sum_congr rfl
    intro j hj
    have hh : α+j < M := by have := mem_range.mp hj; omega
    change ext0 (giso M hM x).ofLp (α+j) = _
    rw [ext0,dite_eq_left hh]
    exact giso_apply hM x ⟨α+j,hh⟩
  rw [he]
  have hsum := sum_range_add (nvec x.ofLp) α i
  rw [nvec_sum] at hsum
  rw [nvec_sum] at hsum
  change gsum M 0 (Real.sqrt M*z 0) (α+i) z =
    gsum M 0 (Real.sqrt M*z 0) α z + _ at hsum
  have hG (m : ℕ) : gsum M 0 (Real.sqrt M*z 0) m z = gsum M 0 (Real.sqrt M*w 0) m w := by
    rw [hz 0 (by omega),bridge_gsum_congr _ _ _ _ _ _ (fun m _ hm => hz m (by omega))]
  rw [hG (α+i),hG α] at hsum
  linarith only [hsum]

theorem bridge_trace_terminal_gaussian (r M k j : ℕ) (hM : 1 ≤ M) (w : ℕ → ℝ)
    (B : BridgeTraceEntry) (hB : B ∈ bridgeTrace r ⟨⟨0,M,j⟩,k,Real.sqrt M*w 0⟩ w)
    (hl : 0 < B.node.length) (i : ℕ) (hi : i ≤ B.node.length) :
    gsum B.node.length B.node.start B.total i w - (i:ℝ)*(B.total/B.node.length) =
      bridgeBlockGaussian (bridgeGaussianVector M hM w) B.node.start B.node.length i := by
  obtain ⟨_,hM',hG⟩ := bridgeTrace_gaussian_restriction r ⟨⟨0,M,j⟩,k,Real.sqrt M*w 0⟩ w B hB
  have hM'' : B.node.start+B.node.length ≤ M := by simpa only [zero_add] using hM'
  have hTot := hG B.node.length le_rfl
  rw [gsum_full _ _ _ _ hl] at hTot
  have hPart := hG i hi
  simp only [Nat.sub_zero] at hTot hPart
  unfold bridgeBlockGaussian
  rw [bridge_raw_block_partial M _ _ hM (by omega) w,bridge_raw_block_partial M _ _ hM hM'' w,
    ← hTot,← hPart]
  ring

end Diffuse
