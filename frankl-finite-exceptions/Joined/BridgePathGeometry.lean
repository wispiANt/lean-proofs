module

public import Mathlib.Data.List.Nodup
public import Joined.BridgeCountInnovation
public import Joined.BridgeTents

@[expose] public section

/-! The deterministic binary path followed by a fixed cut (§3.2). -/

open Finset

noncomputable section

namespace Diffuse

structure BridgeNode where
  start : ℕ
  length : ℕ
  offset : ℕ

def BridgeNode.midpoint (N : BridgeNode) : ℕ := N.start + N.length/2

def BridgeNode.child (N : BridgeNode) : BridgeNode :=
  if N.offset ≤ N.length/2 then ⟨N.start,N.length/2,N.offset⟩
  else ⟨N.midpoint,N.length-N.length/2,N.offset-N.length/2⟩

def BridgeNode.tent (N : BridgeNode) : ℝ :=
  if N.offset ≤ N.length/2 then (N.offset : ℝ)/(N.length/2 : ℕ)
  else ((N.length : ℝ)-N.offset)/((N.length : ℝ)-(N.length/2 : ℕ))

private theorem bridge_child_length_lt (N : BridgeNode) (h : 2 ≤ N.length) :
    N.child.length < N.length := by
  unfold BridgeNode.child
  split <;> dsimp <;> omega

def bridgePathNodes (r : ℕ) (N : BridgeNode) : List BridgeNode :=
  if _h : 2*r ≤ N.length ∧ 2 ≤ N.length then N :: bridgePathNodes r N.child else []
termination_by N.length
decreasing_by exact bridge_child_length_lt N _h.2

private theorem child_geometry (r M j : ℕ) (N : BridgeNode)
    (h : 2*r ≤ N.length ∧ 2 ≤ N.length)
    (hN : N.offset ≤ N.length ∧ N.start+N.length ≤ M ∧ N.start+N.offset = j) :
    N.child.offset ≤ N.child.length ∧ N.child.start + N.child.length ≤ M ∧
      N.child.start+N.child.offset = j ∧ r ≤ N.child.length ∧
      3*N.child.length ≤ 2*N.length := by
  obtain ⟨hL,hR,_,hL',_,hR'⟩ := bridge_balanced_child_lengths h.2 h.1
  unfold BridgeNode.child BridgeNode.midpoint
  split <;> dsimp <;> omega

theorem bridgePathNodes_midpoints (r : ℕ) (N : BridgeNode) :
    ((bridgePathNodes r N).map BridgeNode.midpoint).Nodup ∧
      ∀ i ∈ (bridgePathNodes r N).map BridgeNode.midpoint, N.start < i ∧ i < N.start+N.length := by
  induction hl : N.length using Nat.strong_induction_on generalizing N with
  | _ l ih =>
    rw [bridgePathNodes]
    by_cases h : 2*r ≤ N.length ∧ 2 ≤ N.length
    · rw [dite_eq_left h,List.map_cons,List.nodup_cons]
      obtain ⟨hd,hInt⟩ := ih N.child.length (hl ▸ bridge_child_length_lt N h.2) N.child rfl
      have hg (i : ℕ) (hi : i ∈ (bridgePathNodes r N.child).map BridgeNode.midpoint) :
          i ≠ N.midpoint ∧ N.start < i ∧ i < N.start+N.length := by
        have h := hInt i hi
        unfold BridgeNode.child BridgeNode.midpoint at *
        split at h <;> dsimp at h <;> omega
      refine ⟨⟨fun hi => (hg _ hi).1 rfl,hd⟩,fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl|hi
      · unfold BridgeNode.midpoint
        omega
      · simpa only [hl] using (hg _ hi).2
    · simp [h]

theorem bridgeNode_tent_bounds (M j : ℕ) (N : BridgeNode)
    (hN : N.offset ≤ N.length ∧ N.start+N.length ≤ M ∧ N.start+N.offset = j)
    (hl : 2 ≤ N.length) :
    0 ≤ N.tent ∧ N.tent ≤ min 1 (3*(min j (M-j):ℕ)/(N.length:ℝ)) := by
  have hlen : (0 : ℝ) < N.length := by exact_mod_cast (show 0 < N.length by omega)
  have hθ : min N.offset (N.length-N.offset) ≤ min j (M-j) := by
    exact le_min ((min_le_left _ _).trans (by omega)) ((min_le_right _ _).trans (by omega))
  obtain ⟨_,_,hL,_,hR,_⟩ := bridge_balanced_child_lengths (r := 1) hl (by omega)
  have hdiv : 3*(min N.offset (N.length-N.offset) : ℕ)/(N.length:ℝ) ≤
      3*(min j (M-j) : ℕ)/(N.length:ℝ) := by gcongr
  unfold BridgeNode.tent
  split
  · rename_i hh
    have h₁ : (0 : ℝ) < (N.length/2 : ℕ) := by exact_mod_cast (show 0 < N.length/2 by omega)
    have h₂ : (N.length : ℝ) ≤ 3*(N.length/2 : ℕ) := by exact_mod_cast hL
    refine ⟨by positivity,le_min ((div_le_one h₁).mpr (by exact_mod_cast hh)) ?_⟩
    refine le_trans ?_ hdiv
    rw [min_eq_left (show N.offset ≤ N.length-N.offset by omega),div_le_div_iff₀ h₁ hlen]
    nlinarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) N.offset)]
  · rename_i hh
    have h₁ : (0 : ℝ) < (N.length : ℝ)-(N.length/2 : ℕ) := by
      exact sub_pos.mpr (by exact_mod_cast (show N.length/2 < N.length by omega))
    have h₂ : (N.length : ℝ) ≤ 3*((N.length : ℝ)-(N.length/2 : ℕ)) := by
      rw [← Nat.cast_sub (Nat.div_le_self _ _)]
      exact_mod_cast hR
    have h₃ : (N.offset : ℝ) ≤ N.length := by exact_mod_cast hN.1
    have h₄ : (N.length/2 : ℕ) ≤ N.offset := by omega
    refine ⟨div_nonneg (sub_nonneg.mpr h₃) h₁.le,le_min ((div_le_one h₁).mpr (by
      linarith [show ((N.length/2 : ℕ) : ℝ) ≤ N.offset by exact_mod_cast h₄])) ?_⟩
    refine le_trans ?_ hdiv
    rw [min_eq_right (show N.length-N.offset ≤ N.offset by omega),Nat.cast_sub hN.1,div_le_div_iff₀ h₁ hlen]
    nlinarith only [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h₃)]

/-- The tent weights on a cut path have logarithmic total weight. -/
theorem bridgePathNodes_tent_sum (r M j : ℕ) (N : BridgeNode)
    (hr : 0 < r) (hrN : r ≤ N.length)
    (hN : N.offset ≤ N.length ∧ N.start+N.length ≤ M ∧ N.start+N.offset = j) :
    ((bridgePathNodes r N).map BridgeNode.tent).sum ≤
      6*Real.log (1+3*(min j (M-j):ℕ)/(r:ℝ)) -
        6*Real.log (1+3*(min j (M-j):ℕ)/(N.length:ℝ)) := by
  let a : ℝ := 3*(min j (M-j):ℕ)
  have ha : 0 ≤ a := by positivity
  induction hl : N.length using Nat.strong_induction_on generalizing N with
  | _ l ih =>
    rw [bridgePathNodes]
    have hlen : (0 : ℝ) < N.length := by exact_mod_cast (show 0 < N.length by omega)
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    by_cases h : 2*r ≤ N.length ∧ 2 ≤ N.length
    · rw [dite_eq_left h,List.map_cons,List.sum_cons]
      obtain ⟨hs₀,hs₁,hs₂,hrC,hlenC⟩ := child_geometry r M j N h hN
      have hsub := ih _ (hl ▸ bridge_child_length_lt N h.2) N.child hrC ⟨hs₀,hs₁,hs₂⟩ rfl
      have hC : (0 : ℝ) < N.child.length := by exact_mod_cast (show 0 < N.child.length by omega)
      have hC' : 3*(N.child.length : ℝ) ≤ 2*(N.length : ℝ) := by exact_mod_cast hlenC
      have hratio : a/(N.length:ℝ) ≤ (2/3)*(a/(N.child.length:ℝ)) := by
        rw [← mul_div_assoc,div_le_div_iff₀ hlen hC]
        nlinarith only [mul_le_mul_of_nonneg_left hC' ha]
      have hlog := Real.log_le_log (show 0 < 1+a/(N.length:ℝ) by positivity) (add_le_add le_rfl hratio)
      have ht := tent_weight_log (a := a/(N.child.length:ℝ)) (q := 2/3)
        (by positivity) (by norm_num) (by norm_num)
      have hle := (bridgeNode_tent_bounds M j N hN h.2).2
      change N.tent ≤ min 1 (a/(N.length:ℝ)) at hle
      have hmin : N.tent ≤ min 1 (a/(N.child.length:ℝ)) := by
        refine hle.trans (min_le_min_left _ ?_)
        exact div_le_div_of_nonneg_left ha hC (by exact_mod_cast (bridge_child_length_lt N h.2).le)
      change _ ≤ 6*Real.log (1+a/(r:ℝ))-6*Real.log (1+a/(N.child.length:ℝ)) at hsub
      rw [← hl]
      change _ ≤ 6*Real.log (1+a/(r:ℝ))-6*Real.log (1+a/(N.length:ℝ))
      linarith only [hsub,hlog,ht,hmin]
    · rw [dite_eq_right h,List.map_nil,List.sum_nil,← hl]
      apply sub_nonneg.mpr
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.log_le_log (show 0 < 1+a/(N.length:ℝ) by positivity)
        (add_le_add le_rfl (div_le_div_of_nonneg_left ha hr' (by exact_mod_cast hrN)))

/-- The length envelope on a cut path has logarithmic total weight. -/
theorem bridgePathNodes_lengthWeight_sum (r : ℕ) (N : BridgeNode) (a : ℝ) (ha : 0 ≤ a)
    (hr : 0 < r) (hrN : r ≤ N.length)
    (hi : N.offset ≤ N.length) :
    ((bridgePathNodes r N).map (fun Q => min 1 (a/(Q.length:ℝ)))).sum ≤
      6*Real.log (1+a/(r:ℝ)) -
        6*Real.log (1+a/(N.length:ℝ)) := by
  induction hl : N.length using Nat.strong_induction_on generalizing N with
  | _ l ih =>
    rw [bridgePathNodes]
    have hlen : (0 : ℝ) < N.length := by exact_mod_cast (show 0 < N.length by omega)
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    by_cases h : 2*r ≤ N.length ∧ 2 ≤ N.length
    · rw [dite_eq_left h,List.map_cons,List.sum_cons]
      obtain ⟨hs₀,_,_,hrC,hlenC⟩ := child_geometry r (N.start+N.length) (N.start+N.offset) N h
        ⟨hi,le_rfl,rfl⟩
      have hsub := ih _ (hl ▸ bridge_child_length_lt N h.2) N.child hrC hs₀ rfl
      have hC : (0 : ℝ) < N.child.length := by exact_mod_cast (show 0 < N.child.length by omega)
      have hC' : 3*(N.child.length : ℝ) ≤ 2*(N.length : ℝ) := by exact_mod_cast hlenC
      have hratio : a/(N.length:ℝ) ≤ (2/3)*(a/(N.child.length:ℝ)) := by
        rw [← mul_div_assoc,div_le_div_iff₀ hlen hC]
        nlinarith only [mul_le_mul_of_nonneg_left hC' ha]
      have hlog := Real.log_le_log (show 0 < 1+a/(N.length:ℝ) by positivity) (add_le_add le_rfl hratio)
      have ht := tent_weight_log (a := a/(N.child.length:ℝ)) (q := 2/3)
        (by positivity) (by norm_num) (by norm_num)
      have hmin : min 1 (a/(N.length:ℝ)) ≤ min 1 (a/(N.child.length:ℝ)) := by
        refine min_le_min_left _ ?_
        exact div_le_div_of_nonneg_left ha hC (by exact_mod_cast (bridge_child_length_lt N h.2).le)
      change _ ≤ 6*Real.log (1+a/(r:ℝ))-6*Real.log (1+a/(N.child.length:ℝ)) at hsub
      rw [← hl]
      change _ ≤ 6*Real.log (1+a/(r:ℝ))-6*Real.log (1+a/(N.length:ℝ))
      linarith only [hsub,hlog,ht,hmin]
    · rw [dite_eq_right h,List.map_nil,List.sum_nil,← hl]
      apply sub_nonneg.mpr
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.log_le_log (show 0 < 1+a/(N.length:ℝ) by positivity)
        (add_le_add le_rfl (div_le_div_of_nonneg_left ha hr' (by exact_mod_cast hrN)))

end Diffuse
