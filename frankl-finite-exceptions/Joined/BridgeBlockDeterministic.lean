module

public import Mathlib.Data.List.GetD
public import Joined.BridgeBlockWeights
public import Joined.BridgeTraceError

@[expose] public section

/-! Uniform deterministic error majorization within one terminal block. -/

open Finset

noncomputable section

namespace Diffuse

private theorem bridgeTrace_cut_geometry (r j : ℕ) (A : BridgeTraceEntry) (w : ℕ → ℝ)
    (hA : A.node.start+A.node.offset = j ∧ A.node.offset ≤ A.node.length) :
    ∀ E ∈ bridgeTrace r A w, E.node.start+E.node.offset = j ∧ E.node.offset ≤ E.node.length := by
  induction hl : A.node.length using Nat.strong_induction_on generalizing A with
  | _ l ih =>
    rw [bridgeTrace]
    by_cases hs : 2*r ≤ A.node.length ∧ 2 ≤ A.node.length
    · rw [dite_eq_left hs]
      intro E hE
      rcases List.mem_cons.mp hE with rfl|hh
      · exact hA
      · have hchild : (A.child w).node.start+(A.child w).node.offset = j ∧
            (A.child w).node.offset ≤ (A.child w).node.length := by
          unfold BridgeTraceEntry.child BridgeNode.child BridgeNode.midpoint
          split <;> dsimp <;> omega
        exact ih _ (hl ▸ A.child_lt w hs.2) (A.child w) hchild rfl E hh
    · rw [dite_eq_right hs]
      intro E hE
      simpa only [List.mem_singleton.mp hE] using hA

private theorem atCut_splitError (E : BridgeTraceEntry) (j : ℕ) (σ : ℝ) (w : ℕ → ℝ) :
    (E.atCut j).splitError σ w = E.splitError σ w := rfl

private theorem atCut_countError (E : BridgeTraceEntry) (j : ℕ) (a : ℝ) :
    (E.atCut j).countError a = E.countError a := rfl

theorem bridge_block_deterministic_estimate (r M k β : ℕ) (hM : 1 ≤ M) (hβ : β ≤ M)
    (hr : 0 < r) (hk : k ≤ M) (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1/4)
    (ha'' : a ≤ 2/(r:ℝ)) (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hSplit : ∀ E : BridgeTraceEntry, 2 ≤ E.node.length → E.count ≤ E.node.length →
      |E.splitError (Real.sqrt (a*(1-a))) w| ≤ C*(1+(w E.node.midpoint)^2+(E.countError a)^2)) :
    let A : BridgeTraceEntry := ⟨⟨0,M,β⟩,k,Real.sqrt M*w 0⟩
    let σ := Real.sqrt (a*(1-a))
    ∀ (B : BridgeTraceEntry), (bridgeTrace r A w).getLast? = some B → 0 < B.node.length →
      ∀ j : ℕ, B.node.start < j → j ≤ B.node.start+B.node.length →
      |(A.atCut j).deviation σ w| ≤
        C*((bridgeTrace r A w).dropLast.map (fun E =>
          bridgeBlockWeight M r β E.node*(1+(w E.node.midpoint)^2+(E.countError a)^2))).sum +
        2*(B.countError a)^2+8+
        σ*|bridgeBlockGaussian (bridgeGaussianVector M hM w) B.node.start B.node.length
          (j-B.node.start)| := by
  intro A σ B hB hbl j hj₁ hj₂
  have hjM : j ≤ M := by
    have ⟨_,h,_⟩ := bridgeTrace_gaussian_restriction r A w B (List.mem_of_getLast? hB)
    exact hj₂.trans (by simpa [A] using h)
  let As := A.atCut j
  have hin : (As.node.start + As.node.offset = j ∧ As.node.offset ≤ As.node.length) := by
    simpa [As,A,BridgeTraceEntry.atCut] using hjM
  have htrace := bridgeTrace_data_constant_on_block r A w B hB j hj₁ hj₂
  have hlast : (bridgeTrace r As w).getLast? = some (B.atCut j) := by
    rw [htrace,List.getLast?_map,hB]
    rfl
  obtain ⟨U,hU,hdev⟩ := bridgeTrace_deviation_bound r hr σ As w hk hin.2
  have hUb : U = B.atCut j := Option.some.inj (hU.symm.trans hlast)
  rw [hUb] at hdev
  have hkB := bridgeTrace_count_le r A w hk B (List.mem_of_getLast? hB)
  have hlenB : B.node.length < 2*r := by
    obtain ⟨T,hT,hlt⟩ := bridgeTrace_end_length r hr A w
    rwa [Option.some.inj (hT.symm.trans hB)] at hlt
  have hgm := bridge_trace_terminal_gaussian r M k β hM w B (List.mem_of_getLast? hB)
    hbl (j-B.node.start) (by omega)
  have ht := bridge_terminal_error σ B.node.length B.node.start B.count (j-B.node.start)
    B.total w hbl hkB (by omega)
  have hterm : |(B.atCut j).deviation σ w| ≤
      2*(B.countError a)^2+8+
        σ*|bridgeBlockGaussian (bridgeGaussianVector M hM w) B.node.start B.node.length
          (j-B.node.start)| := by
    change |bridgeLocalDeviation σ B.node.length B.node.start B.count (j-B.node.start) B.total w| ≤ _
    have hcount := bridge_terminal_count_bound r B.node.length a B.count
      (by exact_mod_cast hr) (by positivity) (by exact_mod_cast hlenB.le) ha.le ha'' (by positivity)
    rw [hgm,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at ht
    have hi := add_le_add_right hcount (σ*|bridgeBlockGaussian (bridgeGaussianVector M hM w)
      B.node.start B.node.length (j-B.node.start)|)
    exact ht.trans (by simpa only [BridgeTraceEntry.countError,σ,add_comm] using hi)
  have hsub (E : BridgeTraceEntry) (hE : E ∈ (bridgeTrace r A w).dropLast) :
      (E.atCut j).node.tent * |(E.atCut j).splitError σ w| ≤
        C*(bridgeBlockWeight M r β E.node*(1+(w E.node.midpoint)^2+(E.countError a)^2)) := by
    have hE' := List.dropLast_subset _ hE
    have hN : E.node ∈ bridgePathNodes r A.node := by
      rw [← bridgeTrace_nodes r A w]
      exact List.mem_map_of_mem hE
    have hlE := (bridgePathNodes_splits r A.node _ hN).2
    have hcount := bridgeTrace_count_le r A w hk E hE'
    have hEc : E.atCut j ∈ bridgeTrace r As w := by
      rw [htrace]
      exact List.mem_map_of_mem hE'
    obtain ⟨hs₀,hs₁⟩ := bridgeTrace_cut_geometry r j As w hin _ hEc
    have ⟨_,hs₂,_⟩ := bridgeTrace_gaussian_restriction r As w _ hEc
    have hβB : β ≤ B.node.start+B.node.length ∧ B.node.start ≤ β := by
      have h := bridgeTrace_cut_geometry r β A w ⟨Nat.zero_add β,hβ⟩ B (List.mem_of_getLast? hB)
      omega
    have htent := bridgeBlockWeight_dominates M r β j (E.atCut j).node
      ⟨hs₁,by simpa [As,A,BridgeTraceEntry.atCut] using hs₂,hs₀⟩ hlE (by omega) (by omega)
    have hpos := (bridgeNode_tent_bounds M j (E.atCut j).node
      ⟨hs₁,by simpa [As,A,BridgeTraceEntry.atCut] using hs₂,hs₀⟩ hlE).1
    have hsplit := hSplit E hlE hcount
    have hg : 0 ≤ 1+(w E.node.midpoint)^2+(E.countError a)^2 := by positivity
    rw [atCut_splitError]
    calc
      _ ≤ (E.atCut j).node.tent*(C*(1+(w E.node.midpoint)^2+(E.countError a)^2)) :=
        mul_le_mul_of_nonneg_left hsplit hpos
      _ ≤ bridgeBlockWeight M r β E.node*(C*(1+(w E.node.midpoint)^2+(E.countError a)^2)) :=
        mul_le_mul_of_nonneg_right htent (mul_nonneg hC hg)
      _ = _ := by ring
  have htotal : ((bridgeTrace r As w).dropLast.map (fun E => E.node.tent * |E.splitError σ w|)).sum ≤
      C*((bridgeTrace r A w).dropLast.map (fun E =>
          bridgeBlockWeight M r β E.node*(1+(w E.node.midpoint)^2+(E.countError a)^2))).sum := by
    rw [htrace,← List.map_dropLast,List.map_map,← List.sum_map_mul_left]
    generalize hL : (bridgeTrace r A w).dropLast = L at hsub ⊢
    clear hL
    induction L with
    | nil => simp
    | cons E L ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
      exact add_le_add (hsub E (List.mem_cons_self ..)) (ih fun F hF => hsub F (List.mem_cons_of_mem _ hF))
  linarith only [hdev,hterm,htotal]

end Diffuse
