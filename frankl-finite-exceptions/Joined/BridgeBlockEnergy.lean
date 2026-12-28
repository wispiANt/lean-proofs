module

public import Joined.BridgeActualMoments
public import Joined.BridgeBlockWeights
public import Joined.BridgeNormalMoments
public import Joined.BridgeTerminalIntervals
public import Joined.BridgeTraceError

@[expose] public section

/-! Deterministic envelopes for the two random sums controlling a block. -/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Diffuse

theorem bridge_list_sum_getD {α : Type*} (L : List α) (x : α) (f : α → ℝ) :
    (L.map f).sum = ∑ i ∈ range L.length, f (L.getD i x) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,sum_range_succ']
    simp only [List.getD_cons_zero,List.getD_cons_succ,ih]
    ring

private theorem bridgeTrace_dropLast_length (r : ℕ) (A : BridgeTraceEntry) (w : ℕ → ℝ) :
    (bridgeTrace r A w).dropLast.length = (bridgePathNodes r A.node).length := by
  rw [List.length_dropLast,bridgeTrace_length]
  omega

private theorem bridgeTrace_end_getD (r : ℕ) (A : BridgeTraceEntry) (w : ℕ → ℝ)
    (B : BridgeTraceEntry) (hB : (bridgeTrace r A w).getLast? = some B) :
    (bridgeTrace r A w).getD (bridgePathNodes r A.node).length A = B := by
  have hne : bridgeTrace r A w ≠ [] := by
    intro he
    rw [he] at hB
    cases hB
  have hl := bridgeTrace_length r A w
  have h := List.getLast_of_getLast?_eq_some hB
  rw [List.getLast_eq_getElem] at h
  rw [← show (bridgeTrace r A w).length-1 = (bridgePathNodes r A.node).length by omega,
    List.getD_eq_getElem _ _ (show (bridgeTrace r A w).length-1 < (bridgeTrace r A w).length by omega)]
  exact h

theorem bridge_block_energy_bounds (M r β : ℕ) (A₀ : BridgeTraceEntry)
    (hN : A₀.node = ⟨0,M,β⟩) (hr : 0 < r) (hrM : r ≤ M) (hβ : β ≤ M)
    (a : ℝ) (ha : 0 ≤ a) (hroot : A₀.countError a = 0) :
    let n := (bridgePathNodes r A₀.node).length
    let u (i : ℕ) := bridgeBlockWeight M r β ((bridgePathNodes r A₀.node).getD i A₀.node)
    ∃ v : ℕ → ℝ, (∀ i < n, 0 ≤ v i ∧ v i ≤ 9) ∧
      (∑ i ∈ range n, u i) ≤ 24*bridgeEdgeLog M r β ∧
      (∑ i ∈ range n, v i) ≤ 9*(1+24*bridgeEdgeLog M r β) ∧
      ∀ (S : ℝ) (w : ℕ → ℝ), let A := { A₀ with total := S }
        ∀ B : BridgeTraceEntry, (bridgeTrace r A w).getLast? = some B →
        ((bridgeTrace r A w).dropLast.map (fun E => bridgeBlockWeight M r β E.node *
          (1+(w E.node.midpoint)^2+(E.countError a)^2))).sum + (B.countError a)^2 ≤
            (∑ i ∈ range n, u i) +
            (∑ i ∈ range n, u i*(w (bridgePathMidpoint r A₀.node i))^2) +
            4*∑ i ∈ range n, v i*bridgePathInnovation r A₀ i w := by
  intro n u
  let b (i : ℕ) := if i+1 = n then 1 else u (i+1)
  have hu (i : ℕ) : 0 ≤ u i ∧ u i ≤ 1 := bridgeBlockWeight_bounds M r β _
  have hb (i : ℕ) : 0 ≤ b i ∧ b i ≤ 1 := by
    unfold b
    split
    · norm_num
    · exact hu _
  have hsumu : (∑ i ∈ range n, u i) ≤ 24*bridgeEdgeLog M r β := by
    have h := bridgeBlockWeight_sum M r β hr hrM hβ
    rw [← hN,bridge_list_sum_getD _ A₀.node] at h
    exact h
  have hsumb : (∑ i ∈ range n, b i) ≤ 1+(∑ i ∈ range n, u i) := by
    by_cases h : n = 0
    · simp [h]
    obtain ⟨m,hm⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    rw [hm,sum_range_succ (f := b),sum_range_succ' (f := u)]
    have he (i : ℕ) (hi : i ∈ range m) : b i = u (i+1) := by
      have hj := mem_range.mp hi
      unfold b
      rw [if_neg (by omega)]
    rw [sum_congr rfl he,show b m = 1 by simp [b,hm]]
    linarith only [(hu 0).1]
  -- The weights are the same for every choice of the root Gaussian total.
  obtain ⟨v,hv,hvSum,hV⟩ := bridge_trace_energy_uniform r A₀ a ha hroot b (fun i _ => hb i)
  refine ⟨v,hv,hsumu,(hvSum.trans (mul_le_mul_of_nonneg_left (hsumb.trans (by linarith only [hsumu])) (by norm_num))),?_⟩
  intro S w A B hB
  let T (i : ℕ) := ((bridgeTrace r A w).getD i A).countError a
  have hT0 : T 0 = 0 := by
    unfold T
    rw [List.getD_eq_getElem _ _ (by rw [bridgeTrace_length]; omega),bridgeTrace_getElem_zero]
    exact hroot
  have hTn : T n = B.countError a := by
    unfold T
    rw [bridgeTrace_end_getD r A w B hB]
  have hsame (i : ℕ) : ((bridgeTrace r A₀ w).getD i A₀).countError a = T i := by
    by_cases hi : i < n+1
    · have h₀ : i < (bridgeTrace r A₀ w).length := by rw [bridgeTrace_length]; exact hi
      have h₁ : i < (bridgeTrace r A w).length := by rw [bridgeTrace_length]; exact hi
      have hc₀ := bridgeTrace_getElem_count r A₀ w i h₀
      have hc₁ := bridgeTrace_getElem_count r A w i h₁
      have hnode : ((bridgeTrace r A₀ w)[i]).node = ((bridgeTrace r A w)[i]).node := by
        -- Terminal and nonterminal nodes depend only on the root geometry.
        by_cases hn : i < n
        · rw [bridgeTrace_getElem_node r A₀ w i hn,bridgeTrace_getElem_node r A w i hn]
        · have he : i = n := by omega
          subst i
          -- The last node can be read from either deterministic terminal path.
          have hl₀ := bridgeTrace_end_length r hr A₀ w
          obtain ⟨B₀,hB₀,_⟩ := hl₀
          have hn₀ := bridgeTrace_terminal_node r A₀ w B₀ hB₀
          have hn₁ := bridgeTrace_terminal_node r A w B hB
          rw [← List.getD_eq_getElem _ _ h₀,← List.getD_eq_getElem _ _ h₁,
            bridgeTrace_end_getD r A₀ w B₀ hB₀,bridgeTrace_end_getD r A w B hB,hn₀,hn₁]
      unfold T BridgeTraceEntry.countError
      rw [List.getD_eq_getElem _ _ h₀,List.getD_eq_getElem _ _ h₁,hc₀,hc₁,hnode]
    · unfold T
      rw [List.getD_eq_default _ _ (show (bridgeTrace r A₀ w).length ≤ i by rw [bridgeTrace_length]; omega),
        List.getD_eq_default _ _ (show (bridgeTrace r A w).length ≤ i by rw [bridgeTrace_length]; exact Nat.le_of_not_gt hi)]
      rfl
  have hV' := hV w
  simp_rw [hsame] at hV'
  have hshift : (∑ i ∈ range n, u i*T i^2) + T n^2 =
      ∑ i ∈ range n, b i*T (i+1)^2 := by
    by_cases h : n = 0
    · simp [h,hT0]
    obtain ⟨m,hm⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    rw [hm,sum_range_succ (f := fun i => b i*T (i+1)^2),sum_range_succ' (f := fun i => u i*T i^2)]
    have he (i : ℕ) (hi : i ∈ range m) : b i = u (i+1) := by
      have hj := mem_range.mp hi
      unfold b
      rw [if_neg (by omega)]
    have hsum : (∑ i ∈ range m, b i*T (i+1)^2) = ∑ i ∈ range m, u (i+1)*T (i+1)^2 :=
      sum_congr rfl fun i hi => by rw [he i hi]
    rw [hsum,show b m = 1 by simp [b,hm],hT0]
    ring
  rw [← hshift,hTn] at hV'
  have hList :
      (((bridgeTrace r A w).dropLast).map (fun E => bridgeBlockWeight M r β E.node *
        (1+(w E.node.midpoint)^2+(E.countError a)^2))).sum =
      ∑ i ∈ range n, u i*(1+(w (bridgePathMidpoint r A₀.node i))^2+T i^2) := by
    rw [bridge_list_sum_getD _ A,bridgeTrace_dropLast_length]
    apply sum_congr rfl
    intro i hi
    have hi' : i < n := mem_range.mp hi
    have hs : i < (bridgeTrace r A w).dropLast.length := by rw [bridgeTrace_dropLast_length]; exact hi'
    have hA : i < (bridgeTrace r A w).length := by
      rw [bridgeTrace_length]
      exact hi'.trans (Nat.lt_succ_self _)
    have he := bridgeTrace_getElem_node r A w i hi'
    rw [List.getD_eq_getElem _ _ hs,List.getElem_dropLast,he]
    unfold u T
    rw [List.getD_eq_getElem _ _ hi',List.getD_eq_getElem _ _ hA,bridgePathMidpoint,dite_eq_left hi']
  rw [hList]
  simp_rw [mul_add,mul_one]
  rw [sum_add_distrib,sum_add_distrib]
  linarith only [hV']

end Diffuse
