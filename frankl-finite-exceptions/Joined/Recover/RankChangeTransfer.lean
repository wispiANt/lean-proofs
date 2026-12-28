module

public import Joined.Recover.SliceRankChange

@[expose] public section

open Finset LastStretch

namespace Window.Recover

/-- Iterating the adjacent-rank bound gives a linear error in the
number of labels inserted or deleted. -/
theorem slice_rank_lipschitz (V : Finset ℕ) {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ V.card)
    (w : ℕ → ℝ) (hw : ∀ x ∈ V, 0 ≤ w x) (F : ℝ → ℝ)
    (K : ℝ) (hF : ∀ x y, |F x-F y| ≤ K*|x-y|) :
    |avg V l (fun A => F (∑ x ∈ A, w x)) -
      avg V k (fun A => F (∑ x ∈ A, w x))| ≤
      (l-k : ℕ)*(K*(∑ x ∈ V, w x)/V.card) := by
  let f (A : Finset ℕ) := F (∑ x ∈ A, w x)
  let T := K*(∑ x ∈ V, w x)/V.card
  change |avg V l f-avg V k f| ≤ (l-k : ℕ)*T
  induction l, hkl using Nat.le_induction with
  | base => simp
  | succ l hkl ih =>
    have h₁ := slice_adjacent_lipschitz V l hl w hw F K hF
    have h₂ := ih (by omega)
    change |avg V (l+1) f-avg V l f| ≤ T at h₁
    have h₃ := abs_sub_le (avg V (l+1) f) (avg V l f) (avg V k f)
    refine (h₃.trans (add_le_add h₁ h₂)).trans_eq ?_
    rw [show l+1-k=(l-k)+1 by omega,Nat.cast_add,Nat.cast_one]
    ring

/-- The linear ramp that majorizes a sharp lower threshold and vanishes
at the threshold shifted upwards by the prescribed error. -/
noncomputable def lowerRamp (t δ x : ℝ) : ℝ := max 0 (min 1 ((t+δ-x)/δ))

theorem lowerRamp_lipschitz {t δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    |lowerRamp t δ x-lowerRamp t δ y| ≤ (1/δ)*|x-y| := by
  let f (x : ℝ) := (t+δ-x)/δ
  have h (a b : ℝ) (D : ℝ) (hD : 0 ≤ D) (h : a ≤ b+D) :
      max 0 (min 1 a) ≤ max 0 (min 1 b)+D := by
    apply max_le
    · positivity
    · by_cases hb : 1 ≤ b
      · rw [min_eq_left hb,max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
        linarith only [min_le_left (1 : ℝ) a,hD]
      · have h' : b ≤ 1 := (le_of_not_ge hb)
        rw [min_eq_right h']
        linarith only [min_le_right (1 : ℝ) a,h,le_max_right (0 : ℝ) b]
  let D := (1/δ)*|x-y|
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hxy : f x ≤ f y+D := by
    have hh := mul_le_mul_of_nonneg_right (neg_le_abs (x-y)) (le_of_lt (one_div_pos.mpr hδ))
    dsimp [f,D]
    nlinarith only [hh,show (t+δ-x)/δ-(t+δ-y)/δ = -(x-y)*(1/δ) by ring]
  have hyx : f y ≤ f x+D := by
    have hh := mul_le_mul_of_nonneg_right (le_abs_self (x-y)) (le_of_lt (one_div_pos.mpr hδ))
    dsimp [f,D]
    nlinarith only [hh,show (t+δ-y)/δ-(t+δ-x)/δ = (x-y)*(1/δ) by ring]
  have h₁ := h (f x) (f y) D hD hxy
  have h₂ := h (f y) (f x) D hD hyx
  change |max 0 (min 1 (f x))-max 0 (min 1 (f y))| ≤ D
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

end Window.Recover
