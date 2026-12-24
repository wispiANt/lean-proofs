module

public import EvenHulls.Octagon

@[expose] public section
noncomputable section
namespace EvenHulls.Octagon
open Real

theorem chord (u v : Point) (a b : ℕ) :
    ∃ k < 8, gridSupport 4 ((a:ℝ) • u - (b:ℝ) • v) ≤
      a * |det u (corner k)| + b * |det v (corner k)| := by
  obtain ⟨k,hk,he,_⟩ := gridSupport_attained (m:=4) le_rfl ((a:ℝ) • u - (b:ℝ) • v)
  refine ⟨k,hk,?_⟩
  rw [← he]
  have h : det ((a:ℝ) • u - (b:ℝ) • v) (corner k) =
      a * det u (corner k) + b * (-det v (corner k)) := by simp [det]; ring
  rw [show vertex 4 (radius 4) 0 (-alpha 4) k = corner k from rfl,h]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
    (mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity))

theorem three_bound (a b c : ℕ) {u v w : Point} (hu : u ∈ grid 4 0 0)
    (hv : v ∈ grid 4 0 0) (hw : w ∈ grid 4 0 0) :
    let x := (a:ℝ) • u
    let y := (b:ℝ) • v
    let z := (c:ℝ) • w
    ∃ q ∈ scores 4 (a+b+c), det (x-y) (y-z)/2 + gridSupport 4 (x-y) +
      gridSupport 4 (y-z) + gridSupport 4 (z-x) ≤ base 4 * ↑(a+b+c) + q := by
  dsimp only
  obtain ⟨i,hi,h₁⟩ := chord u v a b
  obtain ⟨j,hj,h₂⟩ := chord v w b c
  obtain ⟨l,hl,h₃⟩ := chord w u c a
  obtain ⟨k,_,hk⟩ := majority_corners hi hj hl
  obtain ⟨q,hq,he⟩ := three_score le_rfl a b c hu hv hw k
  refine ⟨q,hq,?_⟩
  have hd : det ((a:ℝ) • u - (b:ℝ) • v) ((b:ℝ) • v - (c:ℝ) • w) =
      (a:ℝ)*b*det u v + (b:ℝ)*c*det v w + (c:ℝ)*a*det w u := by
    simp [det]
    ring
  rw [hd,he]
  rw [show vertex 4 (radius 4) 0 (-alpha 4) k = corner k from rfl]
  push_cast
  linarith only [h₁,h₂,h₃,
    mul_le_mul_of_nonneg_left (hk u hu).2.2 (Nat.cast_nonneg (α:=ℝ) a),
    mul_le_mul_of_nonneg_left (hk v hv).1 (Nat.cast_nonneg (α:=ℝ) b),
    mul_le_mul_of_nonneg_left (hk w hw).2.1 (Nat.cast_nonneg (α:=ℝ) c),
    mul_le_mul_of_nonneg_left (le_abs_self (det u v)) (show 0 ≤ (a:ℝ)*b by positivity),
    mul_le_mul_of_nonneg_left (le_abs_self (det v w)) (show 0 ≤ (b:ℝ)*c by positivity),
    mul_le_mul_of_nonneg_left (le_abs_self (det w u)) (show 0 ≤ (c:ℝ)*a by positivity)]

end EvenHulls.Octagon
