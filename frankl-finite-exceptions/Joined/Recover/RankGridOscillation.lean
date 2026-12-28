module

public import Joined.Recover.IntervalOscillation
public import Joined.Recover.LocalRankProbabilities

@[expose] public section

open Finset Classical

namespace Window.Recover

set_option maxHeartbeats 1100000 in
/-- On a grid interval to the left of the reference width, the centered
prefix increment is the local centered count plus the constant drift. -/
theorem rank_left_interval_tail (a : Parameters) (J k l u Y : ℕ)
    (hr : 0 < a.r) (hm : width a J ≤ a.n)
    (hk : k ≤ width a J) (hkl : k+l=a.d)
    (hpk : (k : ℝ)/width a J ≤ 6/(a.r : ℝ))
    (hu : u < width a J) (hY : u+Y ≤ width a J) (hY' : 2*Y ≤ width a J)
    {T : ℝ} (hT : 0 ≤ T)
    (hDrift : |(k : ℝ)/width a J-1/(a.r : ℝ)| *(Y : ℝ) ≤ T) :
    density ((Split.pure a J).rank ((k : ℤ)-J))
      (fun X => ∃ y : Fin (Y+1), 2*T ≤
        |centeredAtWidth a X (u+y.val)-centeredAtWidth a X u|) ≤
      2*Real.exp (-(1/216 : ℝ)*T*min 1 (T*a.r/(2*Y))) := by
  classical
  let b := Split.pure a J
  let P (X : Row a.n) := ∃ y : Fin (Y+1), 2*T ≤
    |centeredAtWidth a X (u+y.val)-centeredAtWidth a X u|
  let F (A : Row b.m) := ∃ y : Fin (Y+1), T ≤ |centeredCount k (u+y.val) A-centeredCount k u A|
  apply (rank_density_two_sides b hm k l hkl P F (fun _ => False) ?_).trans
  · have h := interval_oscillation hk hr hpk hu hY hY' hT
    change density (slice b.m k) F ≤ _ at h
    simpa [density] using h
  · intro A _ B _ hX
    left
    obtain ⟨y,hy⟩ := hX
    let X := splitRow hm A B
    have hv : u+y.val ≤ b.m := by change _ ≤ width a J; have := y.isLt; omega
    have hu' : u ≤ b.m := hu.le
    have hY₀ : (y.val : ℝ) ≤ Y := by exact_mod_cast (show y.val ≤ Y by have := y.isLt; omega)
    have he : centeredAtWidth a X (u+y.val)-centeredAtWidth a X u =
        centeredCount k (u+y.val) A-centeredCount k u A+((k : ℝ)/b.m-1/(a.r : ℝ))*y.val := by
      unfold centeredAtWidth centeredCount
      rw [split_prefix_left hm A B hv,split_prefix_left hm A B hu']
      push_cast
      simp only [b,Split.pure,Split.N]
      ring
    have hD : |((k : ℝ)/b.m-1/(a.r : ℝ))*y.val| ≤ T := by
      rw [abs_mul,abs_of_nonneg (show (0 : ℝ) ≤ (y.val : ℝ) from Nat.cast_nonneg y.val)]
      exact (mul_le_mul_of_nonneg_left hY₀ (abs_nonneg _)).trans hDrift
    have hTri := abs_add_le
      (centeredCount k (u+y.val) A-centeredCount k u A) (((k : ℝ)/b.m-1/(a.r : ℝ))*y.val)
    change 2*T ≤ |centeredAtWidth a X (u+y.val)-centeredAtWidth a X u| at hy
    rw [he] at hy
    exact ⟨y,by linarith only [hTri,hy,hD]⟩

set_option maxHeartbeats 1100000 in
/-- The corresponding grid increment on the population to the right
of the reference width. -/
theorem rank_right_interval_tail (a : Parameters) (J k l u Y : ℕ)
    (hr : 0 < a.r) (hm : width a J ≤ a.n)
    (hl : l ≤ a.n-width a J) (hkl : k+l=a.d)
    (hpl : (l : ℝ)/(a.n-width a J : ℕ) ≤ 6/(a.r : ℝ))
    (hu : u < a.n-width a J) (hY : u+Y ≤ a.n-width a J) (hY' : 2*Y ≤ a.n-width a J)
    {T : ℝ} (hT : 0 ≤ T)
    (hDrift : |(l : ℝ)/(a.n-width a J : ℕ)-1/(a.r : ℝ)| *(Y : ℝ) ≤ T) :
    density ((Split.pure a J).rank ((k : ℤ)-J))
      (fun X => ∃ y : Fin (Y+1), 2*T ≤
        |centeredAtWidth a X (width a J+(u+y.val))-centeredAtWidth a X (width a J+u)|) ≤
      2*Real.exp (-(1/216 : ℝ)*T*min 1 (T*a.r/(2*Y))) := by
  classical
  let b := Split.pure a J
  let P (X : Row a.n) := ∃ y : Fin (Y+1), 2*T ≤
    |centeredAtWidth a X (b.m+(u+y.val))-centeredAtWidth a X (b.m+u)|
  let F (B : Row b.N) := ∃ y : Fin (Y+1), T ≤ |centeredCount l (u+y.val) B-centeredCount l u B|
  apply (rank_density_two_sides b hm k l hkl P (fun _ => False) F ?_).trans
  · have h := interval_oscillation hl hr hpl hu hY hY' hT
    change density (slice b.N l) F ≤ _ at h
    simpa [density] using h
  · intro A _ B _ hX
    right
    obtain ⟨y,hy⟩ := hX
    let X := splitRow hm A B
    have hv : b.m ≤ b.m+(u+y.val) := Nat.le_add_right _ _
    have hu' : b.m ≤ b.m+u := Nat.le_add_right _ _
    have hY₀ : (y.val : ℝ) ≤ Y := by exact_mod_cast (show y.val ≤ Y by have := y.isLt; omega)
    have he : centeredAtWidth a X (b.m+(u+y.val))-centeredAtWidth a X (b.m+u) =
        centeredCount l (u+y.val) B-centeredCount l u B+((l : ℝ)/b.N-1/(a.r : ℝ))*y.val := by
      unfold centeredAtWidth centeredCount
      rw [split_prefix_right hm A B hv,split_prefix_right hm A B hu']
      simp only [b,Split.pure,Split.N,Nat.add_sub_cancel_left]
      push_cast
      ring
    have hD : |((l : ℝ)/b.N-1/(a.r : ℝ))*y.val| ≤ T := by
      rw [abs_mul,abs_of_nonneg (show (0 : ℝ) ≤ (y.val : ℝ) from Nat.cast_nonneg y.val)]
      exact (mul_le_mul_of_nonneg_left hY₀ (abs_nonneg _)).trans hDrift
    have hTri := abs_add_le
      (centeredCount l (u+y.val) B-centeredCount l u B) (((l : ℝ)/b.N-1/(a.r : ℝ))*y.val)
    change 2*T ≤ |centeredAtWidth a X (b.m+(u+y.val))-centeredAtWidth a X (b.m+u)| at hy
    rw [he] at hy
    exact ⟨y,by linarith only [hTri,hy,hD]⟩

end Window.Recover
