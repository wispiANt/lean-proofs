module

public import Chord.MeanBoxPieces
public import Chord.ChordClosingMeanGeometry

@[expose] public section

/-! The generated tests describe the ranges of the mean estimates. -/

open Set

namespace Chord.AnalyticKernel.MeanBox

private theorem c (n : ℕ) : (0 : ℝ) ≤ n := Nat.cast_nonneg n

theorem stepBound_sound {v : ℕ} {m h : ℝ} (hm : m ≤ (v : ℝ)/16384) (hs : h ≤ chordRangeMeanStep m) :
    1048576*h ≤ stepBound v := by
  unfold stepBound; unfold chordRangeMeanStep at hs
  split_ifs with hv
  · have hvr : (v : ℝ) ≤ 3840 := by exact_mod_cast hv
    rw [ite_eq_left (by linarith)] at hs
    have := cl (192*v) (d := 5) (by norm_num)
    push_cast at this ⊢; linarith
  · push_cast; split_ifs at hs <;> linarith

private theorem slope_ends (pos : Bool) (d : ℕ) :
    1048576*(if pos then (d : ℝ)/1048576 else 1-(d : ℝ)/1048576) =
      ((if pos then d else 1048576-d : ℕ) : ℝ)-((if pos then 0 else d-1048576 : ℕ) : ℝ) := by
  cases pos
  · simp only [Bool.false_eq_true,ite_false]
    rcases le_total d 1048576 with h | h
    · rw [Nat.cast_sub h,Nat.sub_eq_zero_of_le h]; push_cast; ring
    · rw [Nat.cast_sub h,Nat.sub_eq_zero_of_le h]; push_cast; ring
  · simp only [ite_true]; push_cast; ring

theorem param_low {pos : Bool} {v e d A₀ A₁ b : ℕ} {m V h : ℝ} (hm : 0 < m) (hmv : m ≤ (v : ℝ)/16384)
    (hV : (1+(e : ℝ)/1048576)*(1-m) ≤ V) (hcap : h*V ≤ m*(1-m)) (h₀ : 0 ≤ h)
    (hs : h ≤ chordRangeMeanStep m) :
    Param (mkTest true pos v e d A₀ A₁ b) m (if pos then (d : ℝ)/1048576 else 1-(d : ℝ)/1048576)
      (458/1000-(23/100)*((d : ℝ)/1048576)-(8/100)*m) V h := by
  refine ⟨slope_ends pos d,?_,?_,?_,?_,h₀,stepBound_sound hmv hs⟩ <;> simp only [mkTest,ite_true]
  · have h₁ := fl (23*d) 100
    have h₂ : (480248 : ℝ)-(23*d/100 : ℕ) ≤ (480248-23*d/100 : ℕ) := by
      have : 480248 ≤ (480248-23*d/100)+23*d/100 := by omega
      have : (480248 : ℝ) ≤ (480248-23*d/100 : ℕ)+(23*d/100 : ℕ) := by exact_mod_cast this
      linarith
    push_cast at h₁ ⊢; linarith
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith

theorem param_up {pos : Bool} {u v e d A₀ A₁ b : ℕ} {m V h : ℝ} (hm : 0 < m) (hum : (u : ℝ)/16384 < m)
    (hmv : m ≤ (v : ℝ)/16384) (hv : v ≤ 8192) (hu₁ : v ≤ 1792 ∨ 1792 ≤ u) (hu₂ : v ≤ 6912 ∨ 6912 ≤ u)
    (hd : d ≤ 2097152)
    (hV : (196/100+(e : ℝ)/1048576)*(1-m-chordRangeWidth m) ≤ V) (hcap : h*V ≤ chordRangeVarianceCap m) (h₀ : 0 ≤ h)
    (hs : h ≤ chordRangeMeanStep m) :
    Param (mkTest false pos v e d A₀ A₁ b) m (if pos then (d : ℝ)/1048576 else 1-(d : ℝ)/1048576)
      (39/100-(2/100)*((d : ℝ)/1048576)+(11/100)*m) V h := by
  have hvr : (v : ℝ) ≤ 8192 := by exact_mod_cast hv
  have he := c e
  have ht : ((408943-2*d/100 : ℕ) : ℝ)+(115343 : ℕ)*m-(0 : ℕ) ≤
      (if false = true then -1 else 1)*(1048576*(39/100-(2/100)*((d : ℝ)/1048576)+(11/100)*m)) := by
    have h₁ := cl (2*d) (d := 100) (by norm_num)
    rw [Nat.cast_sub (by omega)]
    simp only [Bool.false_eq_true,ite_false]
    push_cast at h₁ ⊢; linarith
  unfold chordRangeVarianceCap at hcap
  by_cases h₁ : v ≤ 1792
  · have h₁r : (v : ℝ) ≤ 1792 := by exact_mod_cast h₁
    have hw : chordRangeWidth m = 33/50*m := ite_eq_left (by linarith)
    rw [hw] at hV; rw [hw,ite_eq_left (by linarith)] at hcap
    have e₁ := cl (166*(2055208+e)) (d := 100) (by norm_num)
    have e₂ := mul_le_mul_of_nonneg_right e₁ hm.le
    unfold mkTest
    simp only [h₁,ite_true,Bool.false_eq_true,ite_false]
    refine ⟨slope_ends pos d,ht,?_,?_,?_,h₀,stepBound_sound hmv hs⟩ <;> simp only [Nat.cast_zero,zero_add]
    · push_cast at e₂ ⊢; nlinarith
    · push_cast; nlinarith
    · push_cast; linarith
  · have hu : (1792 : ℝ) ≤ u := by exact_mod_cast hu₁.resolve_left h₁
    have hw : chordRangeWidth m = 73/1000 := ite_eq_right (by linarith)
    rw [hw] at hV hcap
    have e₁ := fl (927*(2055208+e)) 1000
    have hlev : ((927*(2055208+e)/1000 : ℕ) : ℝ)-(2055208+e : ℕ)*m ≤ 1048576*V := by
      push_cast at e₁ ⊢; nlinarith
    by_cases h₂ : v ≤ 6912
    · have h₂r : (v : ℝ) ≤ 6912 := by exact_mod_cast h₂
      rw [ite_eq_left (by linarith)] at hcap
      unfold mkTest
      simp only [h₁,h₂,ite_true,Bool.false_eq_true,ite_false]
      refine ⟨slope_ends pos d,ht,hlev,?_,?_,h₀,stepBound_sound hmv hs⟩
      · push_cast; nlinarith
      · push_cast; linarith
    · have hu : (6912 : ℝ) ≤ u := by exact_mod_cast hu₂.resolve_left h₂
      rw [ite_eq_right (by linarith)] at hcap
      unfold mkTest
      simp only [h₁,h₂,Bool.false_eq_true,ite_false]
      refine ⟨slope_ends pos d,ht,hlev,?_,?_,h₀,stepBound_sound hmv hs⟩
      · push_cast; linarith
      · push_cast; linarith

/-- The value is affine in δ, so the two ends of a piece suffice. -/
theorem value_between {T T' : Test} {pos : Bool} {a m δ x y V h : ℝ} {M : ℝ → ℝ} {k l : ℝ} (hM : ∀ δ, M δ = k+l*δ)
    (h₀ : T.lo = T'.lo) (h₁ : T.A₀ = T'.A₀) (h₂ : T.A₁ = T'.A₁) (h₃ : T.b = T'.b)
    (hx : x ≤ δ) (hy : δ ≤ y)
    (H : 0 ≤ value T pos a m (if pos then x else 1-x) (M x) V h)
    (H' : 0 ≤ value T' pos a m (if pos then y else 1-y) (M y) V h) :
    0 ≤ value T pos a m (if pos then δ else 1-δ) (M δ) V h := by
  rcases hx.eq_or_lt with rfl | hx'
  · exact H
  have hxy : 0 < y-x := by linarith
  unfold value at H H' ⊢
  dsimp only at H H' ⊢
  rw [← h₀,← h₁,← h₂,← h₃] at H'
  rw [hM] at H H' ⊢
  generalize ratio a (tilt pos m*a) = ra at *
  generalize moment a (tilt pos m*a) = R at *
  generalize excess a (tilt pos m*a) = K at *
  generalize grow a (tilt pos m*a) = g at *
  unfold Z at H H' ⊢
  generalize (1+h)*(V*(g/(1+h*V*g))) = W at *
  have e₀ : ∀ q : ℝ, q/(V*a) = q*(V*a)⁻¹ := fun q => div_eq_mul_inv _ _
  simp only [e₀] at H H' ⊢
  generalize (V*a)⁻¹ = z at *
  refine nonneg_of_mul_nonneg_right (a := y-x) ?_ hxy
  have p := add_nonneg (mul_nonneg (sub_nonneg.mpr hy) H) (mul_nonneg (sub_nonneg.mpr hx) H')
  refine p.trans_eq ?_
  cases pos <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> ring

end Chord.AnalyticKernel.MeanBox
