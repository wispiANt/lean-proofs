module

public import Joined.WindowRepairs.Step

@[expose] public section

/-! 18.5, step 1, by a finite route. The rows of a pool are drawn one after the other. The next
row has to fall in a window of length `w` at the mean `μ`, on the side given by the sign of the
present surplus, so that the surplus stays in `[-w,w]`. The last row is then in place as well.
Only one-row masses are used, and no normal limit for several rows. -/

namespace WindowRepairs

open Finset Window WindowHomogeneous
open scoped BigOperators

variable {N : ℕ}

/-- The left end of the window for the next of `k` rows. -/
noncomputable def lo (v : Fin N → ℝ) (μ w : ℝ) (k : ℕ) (P : Row N) : ℝ :=
  if k*μ ≤ score v P then μ else μ-w

/-- The next row falls in its window. -/
def InWin (v : Fin N → ℝ) (μ w : ℝ) (k : ℕ) (P X : Row N) : Prop :=
  lo v μ w k P < score v X ∧ score v X ≤ lo v μ w k P+w

/-- Every row but the last falls in its window. -/
def Chain (v : Fin N → ℝ) (μ w : ℝ) : ℕ → Row N → List (Row N) → Prop
  | 0, _, _ => True
  | 1, _, _ => True
  | _+2, _, [] => False
  | k+2, P, X :: t => InWin v μ w (k+2) P X ∧ Chain v μ w (k+1) (P \ X) t

/-- Rows with a usual sum of squares. -/
def RowOk (v : Fin N → ℝ) (β : ℝ) (X : Row N) : Prop := |sq v X-1| ≤ β

/-- What is known about the remaining pool of `k` rows. -/
structure Rest (v : Fin N → ℝ) (d m : ℕ) (β μ w : ℝ) (k : ℕ) (P : Row N) : Prop where
  card : P.card = k*d
  le : k ≤ m
  sq_le : |sq v P-k| ≤ β*(2*m-k)
  near : |score v P-k*μ| ≤ w

/-- The numerical assumptions; `β₁ = 2mβ`. -/
structure Small (v : Fin N → ℝ) (d m : ℕ) (β β₁ τ C w : ℝ) : Prop where
  beta : 0 ≤ β
  beta₁ : 2*m*β ≤ β₁
  small : β₁ ≤ 1/16
  large : (2*(C+2))^2 ≤ β₁*d
  C_nonneg : 0 ≤ C
  tau : ∀ x, |v x| ≤ τ
  w_pos : 0 < w
  w_le : w ≤ 1/4

section
variable {v : Fin N → ℝ} {d m k : ℕ} {β β₁ τ C μ w : ℝ} {P X : Row N}

theorem score_sdiff (v : Fin N → ℝ) (h : X ⊆ P) : score v (P \ X) = score v P-score v X := by
  unfold score; rw [← sum_sdiff h]; ring

theorem sq_sdiff (v : Fin N → ℝ) (h : X ⊆ P) : sq v (P \ X) = sq v P-sq v X :=
  score_sdiff _ h

theorem InWin.near (h : InWin v μ w k P X) (hw : 0 < w) : |score v X-μ| ≤ w := by
  unfold InWin lo at h
  rw [abs_le]
  split_ifs at h <;> constructor <;> linarith [h.1,h.2]

theorem Small.one_le (h : Small v d m β β₁ τ C w) : 1 ≤ β₁*d := by
  have := h.large; have := h.C_nonneg; nlinarith

theorem Small.beta_le (h : Small v d m β β₁ τ C w) (hk : 1 ≤ k) :
    β*(2*m-k) ≤ β₁*k := by
  have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have h₁ := h.beta₁; have h₂ := h.beta
  have h₃ : 0 ≤ β₁ := le_trans (by positivity) h₁
  nlinarith [mul_nonneg h₂ (by linarith : (0:ℝ) ≤ k),mul_nonneg h₃ (by linarith : (0:ℝ) ≤ k-1)]

theorem Rest.typical (h : Rest v d m β μ w k P) (hs : Small v d m β β₁ τ C w) (hμ : |μ| ≤ C)
    (hk : 1 ≤ k) : Typical v d k β₁ P := by
  have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨h.card,h.sq_le.trans (hs.beta_le hk),?_⟩
  have hC := hs.C_nonneg
  have h₁ : |score v P| ≤ k*(2*(C+2)) := by
    have := abs_sub_abs_le_abs_sub (score v P) (k*μ)
    rw [abs_mul,abs_of_pos (by linarith : (0:ℝ) < k)] at this
    nlinarith [h.near,hs.w_le,mul_le_mul_of_nonneg_left hμ (by linarith : (0:ℝ) ≤ k)]
  calc
    (score v P)^2 = |score v P|^2 := (sq_abs _).symm
    _ ≤ (k*(2*(C+2)))^2 := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    _ = k^2*(2*(C+2))^2 := by ring
    _ ≤ k^2*(β₁*d) := mul_le_mul_of_nonneg_left hs.large (by positivity)
    _ = _ := by ring

/-- The pool after a row in its window. -/
theorem Rest.next (h : Rest v d m β μ w (k+1) P) (hX : X ⊆ P) (hc : X.card = d)
    (hok : RowOk v β X) (hin : InWin v μ w (k+1) P X) : Rest v d m β μ w k (P \ X) := by
  refine ⟨by rw [card_sdiff_of_subset hX,h.card,hc,Nat.succ_mul]; omega,by have := h.le; omega,
    ?_,?_⟩
  · rw [sq_sdiff v hX]
    have h₁ := h.sq_le
    push_cast at h₁
    calc
      |sq v P-sq v X-k| = |(sq v P-(k+1))-(sq v X-1)| := by congr 1; ring
      _ ≤ |sq v P-(k+1)|+|sq v X-1| := abs_sub _ _
      _ ≤ β*(2*m-(k+1))+β := add_le_add h₁ hok
      _ = _ := by ring
  · rw [score_sdiff v hX]
    have h₁ := abs_le.mp h.near
    unfold InWin lo at hin
    push_cast at h₁ hin
    rw [abs_le]
    split_ifs at hin with hh <;> constructor <;> nlinarith [h₁.1,h₁.2,hin.1,hin.2]

/-- A pool after the removal of a usual row of moderate score. -/
theorem Rest.remove (h : Rest v d m β μ w (k+2+1) P) (hs : Small v d m β β₁ τ C w)
    (hμ : |μ| ≤ C) (hX : X ⊆ P) (hc : X.card = d) (hok : RowOk v β X)
    (hV : |score v X| ≤ C+1) : Typical v d (k+2) β₁ (P \ X) := by
  have hC := hs.C_nonneg
  have hk₀ : (0:ℝ) ≤ k := Nat.cast_nonneg _
  refine ⟨by rw [card_sdiff_of_subset hX,h.card,hc,Nat.succ_mul (k+2)]; omega,?_,?_⟩
  · refine le_trans ?_ (hs.beta_le (k := k+2) (by omega))
    rw [sq_sdiff v hX]
    have h₁ := h.sq_le
    push_cast at h₁ ⊢
    calc
      |sq v P-sq v X-(k+2)| = |(sq v P-(k+2+1))-(sq v X-1)| := by congr 1; ring
      _ ≤ |sq v P-(k+2+1)|+|sq v X-1| := abs_sub _ _
      _ ≤ β*(2*m-(k+2+1))+β := add_le_add h₁ hok
      _ = _ := by ring
  · rw [score_sdiff v hX]
    have h₁ : |score v P-score v X| ≤ (k+2)*(2*(C+2)) := by
      have h₂ := abs_sub_abs_le_abs_sub (score v P) ((k+2+1:ℕ)*μ)
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k+2+1))] at h₂
      have h₃ := h.near
      have h₄ := mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg (α := ℝ) (k+2+1))
      push_cast at h₂ h₃ h₄
      refine (abs_sub _ _).trans ?_
      nlinarith [hs.w_le,mul_nonneg hk₀ hC]
    push_cast
    calc
      (score v P-score v X)^2 = |score v P-score v X|^2 := (sq_abs _).symm
      _ ≤ ((k+2)*(2*(C+2)))^2 := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
      _ = (k+2)^2*(2*(C+2))^2 := by ring
      _ ≤ (k+2)^2*(β₁*d) := mul_le_mul_of_nonneg_left hs.large (by positivity)
      _ = _ := by ring

/-- The upper and lower window masses for one row. -/
noncomputable def Kp (β₁ τ w : ℝ) : ℝ := w*LastTools.phi 0*(1+2*β₁)+80*τ
noncomputable def Km (β₁ τ w : ℝ) : ℝ := w*LastTools.phi 0*(1-β₁)*(1-2*(2*w)^2)-80*τ

theorem Small.tau_nonneg (h : Small v d m β β₁ τ C w) (x : Fin N) : 0 ≤ τ :=
  (abs_nonneg _).trans (h.tau x)

theorem Kp_nonneg (hτ : 0 ≤ τ) (hw : 0 ≤ w) (hβ : 0 ≤ β₁) : 0 ≤ Kp β₁ τ w := by
  have := LastTools.phi_pos 0; unfold Kp; positivity

theorem Typical.upper (h : Typical v d (k+2) β₁ P) (hs : Small v d m β β₁ τ C w) (hτ : 0 ≤ τ)
    (a : ℝ) :
    rowAvg d P (fun X => ind (a < score v X ∧ score v X ≤ a+w)) ≤
      Kp β₁ τ w*√((k+2)/(k+1)) := by
  have h₁ := row_upper h (by omega) hs.small hs.one_le hs.tau a hs.w_pos.le
  push_cast at h₁
  have hk₀ : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have h₂ : 1 ≤ √(((k:ℝ)+2)/(k+1)) := by
    apply Real.one_le_sqrt.mpr
    rw [le_div_iff₀ (by positivity)]; linarith
  rw [show (k:ℝ)+2-1 = k+1 by ring] at h₁
  refine h₁.trans ?_
  unfold Kp
  nlinarith

theorem Rest.upper (h : Rest v d m β μ w (k+2) P) (hs : Small v d m β β₁ τ C w) (hμ : |μ| ≤ C)
    (hτ : 0 ≤ τ) :
    rowAvg d P (fun X => ind (InWin v μ w (k+2) P X)) ≤ Kp β₁ τ w*√((k+2)/(k+1)) :=
  (h.typical hs hμ (by omega)).upper hs hτ _

theorem Rest.lower (h : Rest v d m β μ w (k+2) P) (hs : Small v d m β β₁ τ C w)
    (hμ : |μ| ≤ C) :
    Km β₁ τ w ≤ rowAvg d P (fun X => ind (InWin v μ w (k+2) P X)) := by
  have hw := hs.w_pos
  have hk₀ : (0:ℝ) < (k+2:ℕ) := by exact_mod_cast (by omega : 0 < k+2)
  have hk₁ : (1:ℝ) ≤ (k+2:ℕ) := by exact_mod_cast (by omega : 1 ≤ k+2)
  have hn : |score v P/(k+2:ℕ)-μ| ≤ w := by
    have : score v P/(k+2:ℕ)-μ = (score v P-(k+2:ℕ)*μ)/(k+2:ℕ) := by field_simp
    rw [this,abs_div,abs_of_pos hk₀,div_le_iff₀ hk₀]
    nlinarith [h.near]
  have h₁ := abs_le.mp hn
  refine row_lower (h.typical hs hμ (by omega)) (by omega) hs.small hs.one_le hs.tau
    hw.le (M := 2*w) (by linarith [hs.w_le]) ?_ ?_
  · unfold lo; split_ifs <;> linarith [h₁.1,h₁.2]
  · unfold lo; split_ifs with hh
    · have : μ ≤ score v P/(k+2:ℕ) := by rw [le_div_iff₀ hk₀]; linarith
      linarith
    · linarith [h₁.1,h₁.2]

end
end WindowRepairs
