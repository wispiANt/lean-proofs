module

public import Joined.BridgeEndpointMarkov
public import Joined.BridgeTraceEnergy
public import Joined.BridgeTraceTerminal

@[expose] public section

/-! A common deterministic weight envelope for every cut in one block. -/

open Finset

noncomputable section

namespace Diffuse

def bridgeEdgeLog (M r j : ℕ) : ℝ :=
  Real.log (((2:ℕ):ℝ)+(min j (M-j):ℕ)/(r:ℝ))

def bridgeBlockWeight (M r β : ℕ) (Q : BridgeNode) : ℝ :=
  min 1 (3*((min β (M-β):ℕ)+2*(r:ℝ))/(Q.length:ℝ))

theorem bridgeBlockWeight_bounds (M r β : ℕ) (Q : BridgeNode) :
    0 ≤ bridgeBlockWeight M r β Q ∧ bridgeBlockWeight M r β Q ≤ 1 :=
  ⟨le_min zero_le_one (by positivity),min_le_left _ _⟩

theorem bridgeBlockWeight_dominates (M r β j : ℕ) (Q : BridgeNode)
    (hQ : Q.offset ≤ Q.length ∧ Q.start+Q.length ≤ M ∧ Q.start+Q.offset = j)
    (hl : 2 ≤ Q.length) (h₁ : j ≤ β+2*r) (h₂ : β ≤ j+2*r) :
    Q.tent ≤ bridgeBlockWeight M r β Q := by
  apply (bridgeNode_tent_bounds M j Q hQ hl).2.trans
  unfold bridgeBlockWeight
  have hd : min j (M-j) ≤ min β (M-β)+2*r := by
    rcases le_total β (M-β) with h|h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans h₁
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (by omega)
  have hd' : ((min j (M-j) : ℕ):ℝ) ≤ (min β (M-β):ℕ)+2*(r:ℝ) := by exact_mod_cast hd
  exact min_le_min_left _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd' (by norm_num)) (Nat.cast_nonneg _))

theorem bridgeBlockWeight_sum (M r β : ℕ) (hr : 0 < r) (hrM : r ≤ M) (hβ : β ≤ M) :
    ((bridgePathNodes r ⟨0,M,β⟩).map (bridgeBlockWeight M r β)).sum ≤ 24*bridgeEdgeLog M r β := by
  let a : ℝ := 3*((min β (M-β):ℕ)+2*(r:ℝ))
  let W : ℝ := 2+(min β (M-β):ℕ)/(r:ℝ)
  have ha : 0 ≤ a := by positivity
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hu := bridgePathNodes_lengthWeight_sum r ⟨0,M,β⟩ a ha hr hrM hβ
  have hp : 0 ≤ Real.log (1+a/(M:ℝ)) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hW : 2 ≤ W := by exact le_add_of_nonneg_right (by positivity)
  have hlog : Real.log (1+a/(r:ℝ)) ≤ 4*Real.log W := by
    have hW₀ : 0 ≤ W := by linarith only [hW]
    rw [← show Real.log (W^4) = 4*Real.log W by simpa only [Nat.cast_ofNat] using Real.log_pow W 4]
    apply Real.log_le_log (by positivity)
    have he : 1+a/(r:ℝ) = 1+3*W := by dsimp [a,W]; field_simp [hr'.ne']; ring
    rw [he]
    have h₁ : 2*W ≤ W^2 := by nlinarith only [mul_le_mul_of_nonneg_right hW (show 0 ≤ W by linarith)]
    have h₂ : 2*W^2 ≤ W^3 := by nlinarith only [mul_le_mul_of_nonneg_right hW (sq_nonneg W)]
    have h₃ : 2*W^3 ≤ W^4 := by
      nlinarith only [mul_le_mul_of_nonneg_right hW (show 0 ≤ W^3 by positivity)]
    linarith
  change _ ≤ 24*Real.log W
  exact hu.trans (by dsimp only at hp hu; linarith only [hp,hlog])

end Diffuse
