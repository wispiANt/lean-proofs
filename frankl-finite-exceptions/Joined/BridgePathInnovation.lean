module

public import Joined.BridgeInfiniteCoordinates
public import Joined.BridgeInnovationLaw
public import Joined.BridgeTraceIndex

@[expose] public section

/-! Adapted count innovations on the actual recursive path. -/

open Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Diffuse

def bridgePathMidpoint (r : ℕ) (N : BridgeNode) (j : ℕ) : ℕ :=
  if h : j < (bridgePathNodes r N).length then (bridgePathNodes r N)[j].midpoint
  else N.start+N.length+j

theorem bridgePathMidpoint_injective (r : ℕ) (N : BridgeNode) :
    Injective (bridgePathMidpoint r N) := by
  intro i j he
  let L := bridgePathNodes r N
  have hd := (bridgePathNodes_midpoints r N).1
  have hI := (bridgePathNodes_midpoints r N).2
  have hlt (k : ℕ) (hk : k < L.length) : L[k].midpoint < N.start+N.length :=
    (hI _ (List.mem_map.mpr ⟨L[k],List.getElem_mem _,rfl⟩)).2
  unfold bridgePathMidpoint at he
  by_cases hi : i < L.length <;> by_cases hj : j < L.length
  · rw [dite_eq_left hi,dite_eq_left hj] at he
    apply hd.getElem_inj_iff.mp
    rw [List.getElem_map,List.getElem_map]
    all_goals first | exact he | simpa only [List.length_map] using hj | simpa only [List.length_map] using hi
  · rw [dite_eq_left hi,dite_eq_right hj] at he
    have hlt' : (bridgePathNodes r N)[i].midpoint < N.start+N.length := hlt i hi
    omega
  · rw [dite_eq_right hi,dite_eq_left hj] at he
    have hlt' : (bridgePathNodes r N)[j].midpoint < N.start+N.length := hlt j hj
    omega
  · rw [dite_eq_right hi,dite_eq_right hj] at he
    omega

theorem bridgeCountBefore_update_late (r : ℕ) (N : BridgeNode) (k i j : ℕ)
    (hij : i ≤ j) (w : ℕ → ℝ) (x : ℝ) :
    bridgeCountBefore (bridgePathNodes r N) k (update w (bridgePathMidpoint r N j) x) i =
      bridgeCountBefore (bridgePathNodes r N) k w i := by
  apply bridgeCountBefore_congr
  intro Q hQ
  obtain ⟨m,hm,he⟩ := List.mem_iff_getElem.mp hQ
  have hm' := hm
  rw [List.length_take] at hm'
  have hm₁ : m < i := hm'.trans_le (Nat.min_le_left _ _)
  have hm₂ : m < (bridgePathNodes r N).length := hm'.trans_le (Nat.min_le_right _ _)
  have hmid : Q.midpoint = bridgePathMidpoint r N m := by
    have h := congrArg BridgeNode.midpoint he
    rw [List.getElem_take] at h
    rw [bridgePathMidpoint,dite_eq_left hm₂]
    exact h.symm
  rw [hmid,update_of_ne]
  exact fun h => (not_le_of_gt hm₁) ((bridgePathMidpoint_injective r N h) ▸ hij)

def bridgePathInnovation (r : ℕ) (A : BridgeTraceEntry) (j : ℕ) (w : ℕ → ℝ) : ℝ :=
  let L := bridgePathNodes r A.node
  if hj : j < L.length then
    let N := L[j]
    let k := bridgeCountBefore L A.count w j
    (Real.sqrt (N.childCount k w : ℝ) - Real.sqrt ((k : ℝ)*N.child.length/N.length))^2
  else 0

theorem bridgePathInnovation_nonneg (r : ℕ) (A : BridgeTraceEntry) (j : ℕ) (w : ℕ → ℝ) :
    0 ≤ bridgePathInnovation r A j w := by
  unfold bridgePathInnovation
  dsimp only
  split
  · exact sq_nonneg _
  · exact le_rfl

set_option maxHeartbeats 1000000 in
theorem bridgePathInnovation_measurable (r : ℕ) (A : BridgeTraceEntry) (j : ℕ) :
    Measurable (bridgePathInnovation r A j) := by
  let L := bridgePathNodes r A.node
  by_cases hj : j < L.length
  · let N := L[j]
    let k (w : ℕ → ℝ) := bridgeCountBefore L A.count w j
    have hm := bridgeCountBefore_measurable L A.count j
    have hc : Measurable (fun w => N.childCount (k w) w) := by
      have h : Measurable (fun p : ℕ × (ℕ → ℝ) => N.childCount p.1 p.2) :=
        measurable_from_prod_countable_right N.childCount_measurable
      have hp : Measurable (fun w : ℕ → ℝ => (k w,w)) := hm.prodMk measurable_id
      change Measurable ((fun p : ℕ × (ℕ → ℝ) => N.childCount p.1 p.2) ∘ (fun w => (k w,w)))
      exact h.comp hp
    have he : bridgePathInnovation r A j = fun w =>
        (Real.sqrt (N.childCount (k w) w : ℝ) - Real.sqrt ((k w : ℝ)*N.child.length/N.length))^2 := by
      funext w
      exact dite_eq_left hj
    rw [he]
    exact (((Measurable.of_discrete (f := fun i : ℕ => Real.sqrt (i:ℝ))).comp hc).sub
      ((Measurable.of_discrete (f := fun i : ℕ => Real.sqrt ((i:ℝ)*N.child.length/N.length))).comp hm)).pow_const _
  · have he : bridgePathInnovation r A j = fun _ => 0 := by funext w; exact dite_eq_right hj
    rw [he]
    exact measurable_const

private theorem bridge_childCount_update_early (r : ℕ) (A : BridgeTraceEntry)
    (i j k : ℕ) (hi : i < (bridgePathNodes r A.node).length) (hij : i < j) (w : ℕ → ℝ)
    (x : ℝ) :
    ((bridgePathNodes r A.node)[i]).childCount k (update w (bridgePathMidpoint r A.node j) x) =
      ((bridgePathNodes r A.node)[i]).childCount k w := by
  apply BridgeNode.childCount_congr
  have hm : bridgePathMidpoint r A.node i = ((bridgePathNodes r A.node)[i]).midpoint := by
    rw [bridgePathMidpoint,dite_eq_left hi]
  rw [← hm]
  exact update_of_ne (fun h => hij.ne (bridgePathMidpoint_injective r A.node h)) _ _

theorem bridgePathInnovation_update_late (r : ℕ) (A : BridgeTraceEntry) (i j : ℕ)
    (hij : i < j) (w : ℕ → ℝ) (x : ℝ) :
    bridgePathInnovation r A i (update w (bridgePathMidpoint r A.node j) x) =
      bridgePathInnovation r A i w := by
  unfold bridgePathInnovation
  dsimp only
  split
  · rename_i hi
    rw [bridgeCountBefore_update_late _ _ _ _ _ hij.le,bridge_childCount_update_early _ _ _ _ _ hi hij]
  · rfl

/-- Replacing the midpoint normal by a fresh draw gives the correct
one-step conditional moment bound for the actual trace. -/
theorem bridgePathInnovation_step (r : ℕ) (A : BridgeTraceEntry)
    (hk : A.count ≤ A.node.length) (j : ℕ) (w : ℕ → ℝ)
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/8) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (s*bridgePathInnovation r A j
      (update w (bridgePathMidpoint r A.node j) x))) ∂gaussianReal 0 1) ≤
        ENNReal.ofReal (Real.exp (6*s)) := by
  let L := bridgePathNodes r A.node
  by_cases hj : j < L.length
  · let N := L[j]
    let k := bridgeCountBefore L A.count w j
    have hj' : j < (bridgeTrace r A w).length := by rw [bridgeTrace_length]; exact hj.trans (Nat.lt_succ_self _)
    have hk' : k ≤ N.length := by
      have hh := bridgeTrace_count_le r A w hk _ (List.getElem_mem hj')
      rw [bridgeTrace_getElem_count r A w j hj',bridgeTrace_getElem_node r A w j hj] at hh
      exact hh
    have hin (x : ℝ) : bridgePathInnovation r A j (update w (bridgePathMidpoint r A.node j) x) =
        (Real.sqrt ((if N.offset ≤ N.length/2 then splitChildCount N.length k x
          else k-splitChildCount N.length k x) : ℕ) -
          Real.sqrt ((k : ℝ)*N.child.length/N.length))^2 := by
      unfold bridgePathInnovation
      have hj₁ : j < (bridgePathNodes r A.node).length := hj
      simp only [dite_eq_left hj₁,bridgeCountBefore_update_late _ _ _ _ _ le_rfl]
      change (Real.sqrt (N.childCount k (update w (bridgePathMidpoint r A.node j) x) : ℝ) -
        Real.sqrt ((k : ℝ)*N.child.length/N.length))^2 = _
      have he : bridgePathMidpoint r A.node j = N.midpoint := dite_eq_left hj
      simp only [BridgeNode.childCount,he,update_self]
    simp_rw [hin]
    by_cases hl : N.offset ≤ N.length/2
    · simpa only [BridgeNode.child,ite_eq_left hl,Bool.false_eq_true,↓reduceIte] using
        bridge_child_innovation_mgf N.length k hk' false s hs hs'
    · simpa only [BridgeNode.child,ite_eq_right hl,↓reduceIte] using
        bridge_child_innovation_mgf N.length k hk' true s hs hs'
  · have hj₁ : ¬ j < (bridgePathNodes r A.node).length := hj
    simp only [bridgePathInnovation,dite_eq_right hj₁,mul_zero,Real.exp_zero,ENNReal.ofReal_one,
      lintegral_const,measure_univ,mul_one]
    exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by positivity))

end Diffuse
