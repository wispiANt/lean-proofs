module

public import Joined.ClipCoefficients
public import Joined.ClipPrefixPullback

@[expose] public section

/-! Apply the two-sided Abel bound to the positive and negative parts
of a clipped decreasing vector. -/

open Finset
open scoped RealInnerProductSpace

noncomputable section

namespace Diffuse

private def leftPositive {M : ℕ} (v : Vec M) (y : ℕ) : ℝ :=
  if h : y-1 < M then max 0 (v ⟨y-1,h⟩) else 0

private def rightNegative {M : ℕ} (v : Vec M) (y : ℕ) : ℝ :=
  if h : 0 < y ∧ y ≤ M then max 0 (-v ⟨M-y,by omega⟩) else 0

private theorem leftPositive_bound {M : ℕ} (v : Vec M) (hv : Antitone v) (y : ℕ)
    (hy : 0 < y) : leftPositive v y ≤ ‖v‖/Real.sqrt (y:ℝ) := by
  unfold leftPositive
  split
  next h =>
    let j : Fin M := ⟨y-1,h⟩
    change max 0 (v j) ≤ _
    by_cases hj : 0 ≤ v j
    · rw [max_eq_right hj]
      have he := decreasing_coeff_upper_energy v hv j hj
      have haj : (j.val:ℝ)+1 = (y:ℝ) := by
        exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ y))
      rw [haj] at he
      apply (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [mul_pow,Real.sq_sqrt (by positivity),mul_comm]
      exact he
    · rw [max_eq_left (le_of_not_ge hj)]
      positivity
  · positivity

private theorem rightNegative_bound {M : ℕ} (v : Vec M) (hv : Antitone v) (y : ℕ)
    (hy : 0 < y) : rightNegative v y ≤ ‖v‖/Real.sqrt (y:ℝ) := by
  unfold rightNegative
  split
  next h =>
    let j : Fin M := ⟨M-y,by omega⟩
    change max 0 (-v j) ≤ _
    by_cases hj : v j ≤ 0
    · rw [max_eq_right (neg_nonneg.mpr hj)]
      have he := decreasing_coeff_lower_energy v hv j hj
      have haj : (M:ℝ)-(j.val:ℝ) = (y:ℝ) := by
        dsimp [j]
        rw [Nat.cast_sub h.2]
        ring
      rw [haj] at he
      apply (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [mul_pow,Real.sq_sqrt (by positivity),neg_sq,mul_comm]
      exact he
    · rw [max_eq_left (neg_nonpos.mpr (le_of_not_ge hj))]
      positivity
  · positivity

theorem g4_clipped_prefix_bound {M L : ℕ} (hL : 0 < L) (hM : 2*L ≤ M)
    (v : Vec M) (hv : Antitone v) (f g : ℕ → ℝ)
    (r A C : ℝ) (hr : 0 < r) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hf : ∑ i ∈ range M, f i = 0) (hg : ∑ i ∈ range M, g i = 0)
    (herr : ∀ y ∈ Ico L (M-L+1), |(∑ i ∈ range y, f i)-(∑ i ∈ range y, g i)| ≤
      C*(A+Real.log (2+(min y (M-y):ℕ)/r))) :
    let c := clipCoefficients v ⟨L-1,by omega⟩ ⟨M-L,by omega⟩
    let V (i : ℕ) := if h : i < M then c ⟨i,h⟩ else 0
    |(∑ i ∈ range M, V i*f i)-(∑ i ∈ range M, V i*g i)| ≤
      2*C*‖v‖*(A+Real.log (2+(L:ℝ)/r)+4)/Real.sqrt (L:ℝ) := by
  intro c V
  have hc (i : ℕ) (hi : i < M) : V i =
      v ⟨max (L-1) (min (M-L) i), by omega⟩ := by
    simp only [V,dif_pos hi]
    rfl
  have hv₀ (y : ℕ) (hy : y ∈ Ico 1 M) (hy' : y ∉ Ico L (M-L+1)) : V (y-1) = V y := by
    obtain ⟨hy₁,hy₂⟩ := mem_Ico.mp hy
    rw [hc _ (by omega),hc _ hy₂]
    apply congrArg v.ofLp
    apply Fin.ext
    change max (L-1) (min (M-L) (y-1)) = max (L-1) (min (M-L) y)
    simp only [mem_Ico,not_and_or,not_le,not_lt] at hy'
    rcases hy' with h|h
    · rw [min_eq_right (show y-1 ≤ M-L by omega),min_eq_right (show y ≤ M-L by omega),
        max_eq_left (show y-1 ≤ L-1 by omega),max_eq_left (show y ≤ L-1 by omega)]
    · rw [min_eq_left (show M-L ≤ y-1 by omega),min_eq_left (show M-L ≤ y by omega)]
  have hvd (y : ℕ) (hy : y ∈ Ico L (M-L+1)) :
      V (y-1)-V y = (leftPositive v y-leftPositive v (y+1))+
        (rightNegative v (M-y)-rightNegative v (M-y+1)) := by
    obtain ⟨hy₁,hy₂⟩ := mem_Ico.mp hy
    have hyM : y < M := by omega
    rw [hc _ (by omega),hc _ hyM]
    have h₁ : max (L-1) (min (M-L) (y-1)) = y-1 := by omega
    have h₂ : max (L-1) (min (M-L) y) = y := by omega
    have h₃ : (y+1)-1 = y := by omega
    have h₄ : M-(M-y) = y := by omega
    have h₅ : M-(M-y+1) = y-1 := by omega
    simp only [h₁,h₂,leftPositive,rightNegative,dif_pos (show y-1 < M by omega),h₃,
      dif_pos hyM,dif_pos (show 0 < M-y ∧ M-y ≤ M by omega),
      dif_pos (show 0 < M-y+1 ∧ M-y+1 ≤ M by omega),h₄,h₅]
    generalize v ⟨y-1,by omega⟩ = a
    generalize v ⟨y,hyM⟩ = b
    have h (x : ℝ) : max 0 (-x) = -min 0 x := by
      rcases le_total x 0 with hx|hx
      · rw [max_eq_right (neg_nonneg.mpr hx),min_eq_right hx]
      · rw [max_eq_left (neg_nonpos.mpr hx),min_eq_left hx,neg_zero]
    rw [h a,h b]
    linarith only [max_add_min 0 a,max_add_min 0 b]
  refine clipped_prefix_pullback M L hL hM V f g (leftPositive v) (rightNegative v)
    r A ‖v‖ C hr hA (norm_nonneg _) hC hf hg hv₀ hvd
    (fun y => ?_) (fun y => ?_) (leftPositive_bound v hv) (rightNegative_bound v hv) ?_ ?_ herr
  · unfold leftPositive
    split <;> positivity
  · unfold rightNegative
    split <;> positivity
  · intro y hy
    obtain ⟨hy₁,hy₂⟩ := mem_Ico.mp hy
    unfold leftPositive
    simp only [show y+1-1 = y by omega,dif_pos (show y < M by omega),dif_pos (show y-1 < M by omega)]
    exact max_le_max_left _ (hv (show (⟨y-1,by omega⟩ : Fin M) ≤ ⟨y,by omega⟩ from Nat.sub_le _ _))
  · intro y hy
    obtain ⟨hy₁,hy₂⟩ := mem_Ico.mp hy
    unfold rightNegative
    simp only [dif_pos (show 0 < y ∧ y ≤ M by omega),dif_pos (show 0 < y+1 ∧ y+1 ≤ M by omega)]
    exact max_le_max_left _ (neg_le_neg (hv (show (⟨M-(y+1),by omega⟩ : Fin M) ≤ ⟨M-y,by omega⟩
      from Nat.sub_le_sub_left (Nat.le_succ _) _)))

end Diffuse
