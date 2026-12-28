module

public import Joined.BridgeBisectionLaw
public import Joined.BridgePathDecompose
public import Joined.BridgePathGeometry

@[expose] public section

/-! Counting and deviation identities along the deterministic path
to a cut, with the terminal interval included. -/

open Finset MeasureTheory

noncomputable section

namespace Diffuse

def BridgeNode.childCount (N : BridgeNode) (k : ℕ) (w : ℕ → ℝ) : ℕ :=
  let q := splitChildCount N.length k (w N.midpoint)
  if N.offset ≤ N.length/2 then q else k-q

def BridgeNode.childSum (N : BridgeNode) (S : ℝ) (w : ℕ → ℝ) : ℝ :=
  if N.offset ≤ N.length/2 then lsum N.length N.start S w
  else S-lsum N.length N.start S w

theorem BridgeNode.childCount_le (N : BridgeNode) (k : ℕ) (w : ℕ → ℝ)
    (hk : k ≤ N.length) : N.childCount k w ≤ N.child.length := by
  obtain ⟨hL,_,hR⟩ := splitChildCount_support hk (w N.midpoint)
  unfold BridgeNode.childCount BridgeNode.child
  dsimp only
  split <;> assumption

theorem BridgeNode.childCount_measurable (N : BridgeNode) (k : ℕ) :
    Measurable (N.childCount k) := by
  unfold BridgeNode.childCount
  have he : Measurable (fun w : ℕ → ℝ => w N.midpoint) := measurable_pi_apply N.midpoint
  have h := (splitChildCount_cdf_measurable N.length k).comp he
  by_cases h' : N.offset ≤ N.length/2
  · simp only [ite_eq_left h']
    change Measurable (splitChildCount N.length k ∘ (fun w : ℕ → ℝ => w N.midpoint))
    exact h
  · simp only [ite_eq_right h']
    change Measurable ((fun q : ℕ => k-q) ∘ ((splitChildCount N.length k) ∘
      (fun w : ℕ → ℝ => w N.midpoint)))
    exact (Measurable.of_discrete (f := fun q : ℕ => k-q)).comp h

theorem BridgeNode.childCount_congr (N : BridgeNode) (k : ℕ) (v w : ℕ → ℝ)
    (hw : v N.midpoint = w N.midpoint) : N.childCount k v = N.childCount k w := by
  simp only [BridgeNode.childCount,hw]

structure BridgeTraceEntry where
  node : BridgeNode
  count : ℕ
  total : ℝ

def BridgeTraceEntry.child (A : BridgeTraceEntry) (w : ℕ → ℝ) : BridgeTraceEntry :=
  ⟨A.node.child,A.node.childCount A.count w,A.node.childSum A.total w⟩

theorem BridgeTraceEntry.child_lt (A : BridgeTraceEntry) (w : ℕ → ℝ) (h : 2 ≤ A.node.length) :
    (A.child w).node.length < A.node.length := by
  unfold BridgeTraceEntry.child BridgeNode.child
  split <;> dsimp <;> omega

def bridgeTrace (r : ℕ) (A : BridgeTraceEntry) (w : ℕ → ℝ) : List BridgeTraceEntry :=
  if _h : 2*r ≤ A.node.length ∧ 2 ≤ A.node.length then
    A :: bridgeTrace r (A.child w) w
  else [A]
termination_by A.node.length
decreasing_by exact A.child_lt w _h.2

def BridgeTraceEntry.deviation (A : BridgeTraceEntry) (σ : ℝ) (w : ℕ → ℝ) : ℝ :=
  bridgeLocalDeviation σ A.node.length A.node.start A.count A.node.offset A.total w

def BridgeTraceEntry.splitError (A : BridgeTraceEntry) (σ : ℝ) (w : ℕ → ℝ) : ℝ :=
  let l := A.node.length
  let s := l/2
  let q := splitChildCount l A.count (w A.node.midpoint)
  (q : ℝ) - s*((A.count : ℝ)/l) -
    σ*Real.sqrt ((s : ℝ)*(l-(s : ℝ))/l)*w A.node.midpoint

/-- The midpoint coordinates of the nonterminal trace match the
deterministic path and hence do not depend on the random counts. -/
theorem bridgeTrace_nodes (r : ℕ) (A : BridgeTraceEntry) (w : ℕ → ℝ) :
    ((bridgeTrace r A w).dropLast.map BridgeTraceEntry.node) = bridgePathNodes r A.node := by
  induction hl : A.node.length using Nat.strong_induction_on generalizing A with
  | _ l ih =>
    rw [bridgeTrace,bridgePathNodes]
    by_cases h : 2*r ≤ A.node.length ∧ 2 ≤ A.node.length
    · rw [dite_eq_left h,dite_eq_left h]
      have hn : bridgeTrace r (A.child w) w ≠ [] := by rw [bridgeTrace]; split <;> simp
      rw [List.dropLast_cons_of_ne_nil hn,List.map_cons]
      exact congrArg (List.cons A.node) (ih _ (hl ▸ A.child_lt w h.2) _ rfl)
    · simp [h]

theorem bridgeTrace_count_le (r : ℕ) (A : BridgeTraceEntry) (w : ℕ → ℝ)
    (hk : A.count ≤ A.node.length) :
    ∀ E ∈ bridgeTrace r A w, E.count ≤ E.node.length := by
  induction hl : A.node.length using Nat.strong_induction_on generalizing A with
  | _ l ih =>
    rw [bridgeTrace]
    by_cases h : 2*r ≤ A.node.length ∧ 2 ≤ A.node.length
    · rw [dite_eq_left h]
      intro E hE
      rcases List.mem_cons.mp hE with rfl|hE
      · exact hk
      · exact ih _ (hl ▸ A.child_lt w h.2) _ (A.node.childCount_le _ _ hk) rfl _ hE
    · rw [dite_eq_right h]
      intro E hE
      exact (List.mem_singleton.mp hE).symm ▸ hk

/-- The count state before each split depends only on the earlier
coordinates in the deterministic path. -/
def bridgeCountBefore (L : List BridgeNode) (k : ℕ) (w : ℕ → ℝ) (j : ℕ) : ℕ :=
  (L.take j).foldl (fun q N => N.childCount q w) k

theorem bridgeCountBefore_congr (L : List BridgeNode) (k : ℕ) (v w : ℕ → ℝ) (j : ℕ)
    (h : ∀ N ∈ L.take j, v N.midpoint = w N.midpoint) :
    bridgeCountBefore L k v j = bridgeCountBefore L k w j := by
  unfold bridgeCountBefore
  generalize L.take j = R at *
  induction R generalizing k with
  | nil => rfl
  | cons N R ih =>
    rw [List.foldl_cons,List.foldl_cons,N.childCount_congr k v w (h N (List.mem_cons_self ..))]
    exact ih _ (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))

set_option maxHeartbeats 1000000 in
theorem bridgeCountBefore_measurable (L : List BridgeNode) (k j : ℕ) :
    Measurable (fun w => bridgeCountBefore L k w j) := by
  unfold bridgeCountBefore
  generalize L.take j = R
  have h (q : (ℕ → ℝ) → ℕ) (hq : Measurable q) :
      Measurable (fun w => R.foldl (fun c N => N.childCount c w) (q w)) := by
    induction R generalizing q with
    | nil => exact hq
    | cons N R ih =>
      refine ih (fun w => N.childCount (q w) w) ?_
      have hm : Measurable (fun p : ℕ × (ℕ → ℝ) => N.childCount p.1 p.2) :=
        measurable_from_prod_countable_right N.childCount_measurable
      have hp : Measurable (fun w : ℕ → ℝ => (q w,w)) := hq.prodMk measurable_id
      change Measurable ((fun p : ℕ × (ℕ → ℝ) => N.childCount p.1 p.2) ∘
        (fun w : ℕ → ℝ => (q w,w)))
      exact hm.comp hp
  exact h _ measurable_const

theorem bridgeCountBefore_succ (L : List BridgeNode) (k j : ℕ) (w : ℕ → ℝ) (hj : j < L.length) :
    bridgeCountBefore L k w (j+1) = L[j].childCount (bridgeCountBefore L k w j) w := by
  unfold bridgeCountBefore
  rw [List.take_succ_eq_append_getElem hj,List.foldl_append]
  rfl

end Diffuse
