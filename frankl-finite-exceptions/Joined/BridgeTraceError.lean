module

public import Joined.BridgeTrace
public import Joined.SparseMatchedCoupling

@[expose] public section

/-! Deterministic and one-split error estimates on the trace (§3.2). -/

noncomputable section

namespace Diffuse

theorem BridgeTraceEntry_split_error_bound :
    ∃ C > 0, ∀ (A : BridgeTraceEntry) (a : ℝ) (w : ℕ → ℝ),
      2 ≤ A.node.length → A.count ≤ A.node.length → 0 < a → a ≤ 1/4 →
      |A.splitError (Real.sqrt (a*(1-a))) w| ≤
        C*(1+(w A.node.midpoint)^2+(Real.sqrt A.count-Real.sqrt ((A.node.length:ℝ)*a))^2) := by
  obtain ⟨C,hC,h⟩ := split_coupling_floor
  refine ⟨C,hC,?_⟩
  intro A a w hl hk ha ha'
  let l := A.node.length
  let s := l/2
  let q := splitChildCount l A.count (w A.node.midpoint)
  have hq := (splitQuantile_eq_gaussianNatQuantile hk (w A.node.midpoint)).mpr (show q = _ from rfl)
  have he := h l A.count a (w A.node.midpoint) q hl hk ha ha' hq
  have hp : 0 ≤ a*(1-a) := mul_nonneg ha.le (by linarith)
  have hprod : Real.sqrt (a*(1-a))*Real.sqrt ((s:ℝ)*((l:ℝ)-s)/l) =
      Real.sqrt (a*(1-a)*(s:ℝ)*((l:ℝ)-s)/l) := by
    rw [← Real.sqrt_mul hp]
    congr 1
    ring
  change |(q:ℝ)-(s:ℝ)*((A.count:ℝ)/l) -
    Real.sqrt (a*(1-a))*Real.sqrt ((s:ℝ)*((l:ℝ)-s)/l)*w A.node.midpoint| ≤ _
  rw [hprod,← mul_div_assoc,mul_comm (s:ℝ) (A.count:ℝ)]
  exact he

/-- Terminal entries in a trace have length less than twice the
resolution, including when the initial interval is terminal. -/
theorem bridgeTrace_end_length (r : ℕ) (hr : 0 < r) (A : BridgeTraceEntry) (w : ℕ → ℝ) :
    ∃ U, (bridgeTrace r A w).getLast? = some U ∧ U.node.length < 2*r := by
  induction hl : A.node.length using Nat.strong_induction_on generalizing A with
  | _ l ih =>
    rw [bridgeTrace]
    by_cases h : 2*r ≤ A.node.length ∧ 2 ≤ A.node.length
    · rw [dite_eq_left h]
      obtain ⟨U,hU,hlt⟩ := ih _ (hl ▸ A.child_lt w h.2) (A.child w) rfl
      have hn : bridgeTrace r (A.child w) w ≠ [] := by
        intro h
        rw [h] at hU
        cases hU
      exact ⟨U,by rwa [List.getLast?_cons_of_ne_nil hn],hlt⟩
    · refine ⟨A,by simp [h],?_⟩
      omega

/-- The absolute deviation is bounded by the sum of tent-weighted
split errors and the terminal deviation on its trace. -/
theorem bridgeTrace_deviation_bound (r : ℕ) (hr : 0 < r) (σ : ℝ) (A : BridgeTraceEntry)
    (w : ℕ → ℝ) (hk : A.count ≤ A.node.length) (hi : A.node.offset ≤ A.node.length) :
    ∃ U, (bridgeTrace r A w).getLast? = some U ∧
      |A.deviation σ w| ≤ ((bridgeTrace r A w).dropLast.map
        (fun E => E.node.tent * |E.splitError σ w|)).sum + |U.deviation σ w| := by
  induction hl : A.node.length using Nat.strong_induction_on generalizing A with
  | _ l ih =>
    rw [bridgeTrace]
    by_cases h : 2*r ≤ A.node.length ∧ 2 ≤ A.node.length
    · rw [dite_eq_left h]
      have hci : A.node.child.offset ≤ A.node.child.length := by
        unfold BridgeNode.child
        split <;> dsimp <;> omega
      obtain ⟨U,hU,he⟩ := ih _ (hl ▸ A.child_lt w h.2) (A.child w)
        (A.node.childCount_le _ _ hk) hci rfl
      have hn : bridgeTrace r (A.child w) w ≠ [] := by
        intro h
        rw [h] at hU
        cases hU
      refine ⟨U,by rwa [List.getLast?_cons_of_ne_nil hn],?_⟩
      have hrec : A.deviation σ w = A.node.tent*A.splitError σ w+(A.child w).deviation σ w := by
        unfold BridgeTraceEntry.deviation
        rw [bridge_path_exact r σ w _ _ _ _ _ hk hi]
        rw [bridgePathExpression,ite_eq_right (show ¬ (A.node.length < 2*r ∨ A.node.length ≤ 1) by omega)]
        by_cases hb : A.node.offset ≤ A.node.length/2
        · simp only [BridgeTraceEntry.child,BridgeNode.child,BridgeNode.childCount,BridgeNode.childSum,
            BridgeNode.tent,BridgeTraceEntry.splitError,BridgeNode.midpoint,ite_eq_left hb]
          rw [← bridge_path_exact r σ w _ _ _ _ _ (by
            exact (splitChildCount_support hk _).1) hb]
          rfl
        · simp only [BridgeTraceEntry.child,BridgeNode.child,BridgeNode.childCount,BridgeNode.childSum,
            BridgeNode.tent,BridgeTraceEntry.splitError,BridgeNode.midpoint,ite_eq_right hb]
          rw [← bridge_path_exact r σ w _ _ _ _ _ (by
            exact (splitChildCount_support hk _).2.2) (by omega)]
          rfl
      have ht : 0 ≤ A.node.tent :=
        (bridgeNode_tent_bounds (A.node.start+A.node.length) (A.node.start+A.node.offset) A.node
          ⟨hi,le_rfl,rfl⟩ h.2).1
      rw [hrec,List.dropLast_cons_of_ne_nil hn,List.map_cons,List.sum_cons]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg ht,add_assoc]
      exact add_le_add le_rfl he
    · refine ⟨A,by simp [h],?_⟩
      simp [h]

end Diffuse
