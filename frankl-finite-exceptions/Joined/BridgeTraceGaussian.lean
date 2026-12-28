module

public import Joined.BridgeTrace

@[expose] public section

/-! Gaussian partial sums agree under restriction to a trace interval. -/

namespace Diffuse

/-- Child-local cumulative sums equal the increments of the parent's
cumulative sums over the same interval. -/
theorem BridgeTraceEntry.child_partial_sum (A : BridgeTraceEntry) (w : ℕ → ℝ)
    (h : 2 ≤ A.node.length) (i : ℕ) (hi : i ≤ (A.child w).node.length) :
    let B := A.child w
    gsum B.node.length B.node.start B.total i w =
      gsum A.node.length A.node.start A.total (B.node.start-A.node.start+i) w -
        gsum A.node.length A.node.start A.total (B.node.start-A.node.start) w := by
  intro B
  let N := A.node
  let l := N.length
  let s := l/2
  by_cases hleft : N.offset ≤ s
  · have hB : B = ⟨⟨N.start,s,N.offset⟩,splitChildCount l A.count (w N.midpoint),
        lsum l N.start A.total w⟩ := by
      simp [B,BridgeTraceEntry.child,BridgeNode.child,BridgeNode.childCount,BridgeNode.childSum,hleft,N,l,s]
    have hi' : i ≤ s := by
      change i ≤ B.node.length at hi
      rwa [hB] at hi
    rw [hB]
    change gsum s N.start (lsum l N.start A.total w) i w =
      gsum l N.start A.total (N.start-N.start+i) w -
        gsum l N.start A.total (N.start-N.start) w
    rw [Nat.sub_self,zero_add,gsum_zero,sub_zero]
    exact (gsum_left h hi').symm
  · have hB : B = ⟨⟨N.start+s,l-s,N.offset-s⟩,A.count-splitChildCount l A.count (w N.midpoint),
        A.total-lsum l N.start A.total w⟩ := by
      simp [B,BridgeTraceEntry.child,BridgeNode.child,BridgeNode.childCount,BridgeNode.childSum,
        BridgeNode.midpoint,hleft,N,l,s]
    rw [hB]
    change gsum (l-s) (N.start+s) (A.total-lsum l N.start A.total w) i w =
      gsum l N.start A.total (N.start+s-N.start+i) w -
        gsum l N.start A.total (N.start+s-N.start) w
    rw [Nat.add_sub_cancel_left]
    have hmid : gsum l N.start A.total s w = lsum l N.start A.total w := by
      rw [gsum_left h le_rfl,gsum_full _ _ _ _ (by omega)]
    rw [hmid,gsum_right (j := i) h,add_sub_cancel_left]

theorem bridgeTrace_gaussian_restriction (r : ℕ) (A : BridgeTraceEntry) (w : ℕ → ℝ) :
    ∀ B ∈ bridgeTrace r A w, A.node.start ≤ B.node.start ∧
      B.node.start+B.node.length ≤ A.node.start+A.node.length ∧
      ∀ i ≤ B.node.length,
        gsum B.node.length B.node.start B.total i w =
          gsum A.node.length A.node.start A.total (B.node.start-A.node.start+i) w -
            gsum A.node.length A.node.start A.total (B.node.start-A.node.start) w := by
  induction hl : A.node.length using Nat.strong_induction_on generalizing A with
  | _ l ih =>
    rw [← hl]
    rw [bridgeTrace]
    by_cases h : 2*r ≤ A.node.length ∧ 2 ≤ A.node.length
    · rw [dite_eq_left h]
      intro B hB
      rcases List.mem_cons.mp hB with rfl|hB
      · exact ⟨le_rfl,le_rfl,fun i _ => by simp [gsum_zero]⟩
      · let E := A.child w
        have hE₀ : A.node.start ≤ E.node.start := by
          unfold E BridgeTraceEntry.child BridgeNode.child BridgeNode.midpoint
          split <;> dsimp <;> omega
        have hE₁ : E.node.start+E.node.length ≤ A.node.start+A.node.length := by
          unfold E BridgeTraceEntry.child BridgeNode.child BridgeNode.midpoint
          split <;> dsimp <;> omega
        obtain ⟨hB₀,hB₁,hB₂⟩ := ih _ (hl ▸ A.child_lt w h.2) E rfl B hB
        refine ⟨hE₀.trans hB₀,hB₁.trans hE₁,fun i hi => ?_⟩
        rw [hB₂ i hi]
        have hg₁ : B.node.start-E.node.start+i ≤ E.node.length := by omega
        have hg₂ : B.node.start-E.node.start ≤ E.node.length := by omega
        have he₁ := A.child_partial_sum w h.2 _ hg₁
        have he₂ := A.child_partial_sum w h.2 _ hg₂
        change gsum E.node.length E.node.start E.total (B.node.start-E.node.start+i) w = _ at he₁
        change gsum E.node.length E.node.start E.total (B.node.start-E.node.start) w = _ at he₂
        rw [he₁,he₂]
        change _ = gsum A.node.length A.node.start A.total (B.node.start-A.node.start+i) w -
          gsum A.node.length A.node.start A.total (B.node.start-A.node.start) w
        simp only [show (A.child w).node.start-A.node.start+(B.node.start-E.node.start+i) =
          B.node.start-A.node.start+i by change E.node.start-A.node.start+_ = _; omega,
          show (A.child w).node.start-A.node.start+(B.node.start-E.node.start) =
            B.node.start-A.node.start by change E.node.start-A.node.start+_ = _; omega]
        ring
    · rw [dite_eq_right h]
      intro B hB
      have he := List.mem_singleton.mp hB
      subst B
      exact ⟨le_rfl,le_rfl,fun i _ => by simp [gsum_zero]⟩

end Diffuse
