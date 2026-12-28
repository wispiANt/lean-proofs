module

public import Joined.Location.EmbeddingCrossing

@[expose] public section

namespace Location

open Finset

private theorem right_layer_sum (N : ℕ) (φ : ℕ → ℝ) :
    ∑ k ∈ range N, ((N : ℝ)-k)*(φ (k+1)-φ k) =
      (∑ k ∈ range (N+1), φ k) - ((N : ℝ)+1)*φ 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ (f := fun k => ((Nat.succ N : ℝ)-k)*(φ (k+1)-φ k))]
    push_cast
    have he (k : ℕ) : ((N : ℝ)+1-k)*(φ (k+1)-φ k) =
        ((N : ℝ)-k)*(φ (k+1)-φ k)+(φ (k+1)-φ k) := by ring
    simp_rw [he]
    rw [sum_add_distrib,ih,sum_range_sub,sum_range_succ (f := φ)]
    rw [show N.succ+1=(N+1)+1 by omega, sum_range_succ (f := φ)]
    simp only [sum_range_succ (f := φ)]
    ring

private theorem left_layer_sum (N : ℕ) (φ : ℕ → ℝ) :
    ∑ k ∈ range N, ((k : ℝ)+1)*(φ k-φ (k+1)) =
      (∑ k ∈ range (N+1), φ k) - ((N : ℝ)+1)*φ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ (f := fun k => ((k : ℝ)+1)*(φ k-φ (k+1))),ih,
      sum_range_succ (f := φ)]
    push_cast
    rw [show N.succ+1=(N+1)+1 by omega, sum_range_succ (f := φ)]
    simp only [sum_range_succ (f := φ)]
    ring

private theorem positive_sq_delta (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a-b)^2 ≤ |a^2-b^2| := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr ((sq_le_sq₀ ha hb).mpr h))]
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr h)]
  · rw [abs_of_nonneg (sub_nonneg.mpr ((sq_le_sq₀ hb ha).mpr h))]
    nlinarith only [mul_nonneg hb (sub_nonneg.mpr h)]

/-- A finite form of the layer-cake step of §19.5. It controls the square
of the change by the average square of the monotone function itself.
The mesh here has N+1 equally sized cells. -/
theorem mesh_square_displacement {Ω : Type*} (U : Finset Ω) (N : ℕ)
    (x y : Ω → ℕ) (p : Ω → ℝ) (w : ℕ → ℝ) (E : ℝ) (hE : 0 ≤ E)
    (hp : ∀ z ∈ U, 0 ≤ p z) (hw : Monotone w)
    (hxy : ∀ z ∈ U, x z ≤ N ∧ y z ≤ N)
    (hcross : ∀ k ∈ range N,
      (∑ z ∈ U, if (k < x z ∧ y z ≤ k) ∨ (k < y z ∧ x z ≤ k) then p z else 0) ≤
        E * min ((k : ℝ)+1) ((N : ℝ)-k)) :
    ∑ z ∈ U, p z*(w (x z)-w (y z))^2 ≤ (E+E) * ∑ k ∈ range (N+1), w k^2 := by
  let u (k : ℕ) := max (w k) 0
  let v (k : ℕ) := max (-(w k)) 0
  have hu : Monotone u := hw.max monotone_const
  have hv : Antitone v := (hw.neg).max antitone_const
  have hu₂ : Monotone (fun k => (u k)^2) := fun a b hab =>
    (sq_le_sq₀ (le_max_right _ _) (le_max_right _ _)).mpr (hu hab)
  have hv₂ : Monotone (fun k => -(v k)^2) := fun a b hab => neg_le_neg
    ((sq_le_sq₀ (le_max_right _ _) (le_max_right _ _)).mpr (hv hab))
  have hU := mesh_increment_of_crossing U N x y p (fun k => u k^2)
    (fun k => E*((N : ℝ)-k)) hu₂ hxy (fun k hk =>
      (hcross k hk).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hE))
  have hV := mesh_increment_of_crossing U N x y p (fun k => -(v k)^2)
    (fun k => E*((k : ℝ)+1)) hv₂ hxy (fun k hk =>
      (hcross k hk).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hE))
  have hpun (k : ℕ) : u k * v k = 0 := by
    rcases le_total 0 (w k) with h | h
    · simp [u,v,max_eq_right (neg_nonpos.mpr h)]
    · simp [u,max_eq_right h]
  have hwu (k : ℕ) : w k = u k-v k := by
    rcases le_total 0 (w k) with h | h
    · simp [u,v,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    · simp [u,v,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
  have hs (i j : ℕ) : (w i-w j)^2 ≤ 2*(|u i^2-u j^2|+|v i^2-v j^2|) := by
    rw [hwu i,hwu j]
    have h₁ := positive_sq_delta (u i) (u j) (le_max_right _ _) (le_max_right _ _)
    have h₂ := positive_sq_delta (v i) (v j) (le_max_right _ _) (le_max_right _ _)
    nlinarith only [h₁,h₂,sq_nonneg (u i-u j+v i-v j)]
  -- The positive and negative parts may change in opposite directions,
  -- so the cross term is bounded by the same two layer sums.
  have hu' : (∑ z ∈ U, p z*|u (x z)^2-u (y z)^2|) ≤
      E*(∑ k ∈ range (N+1), u k^2) := by
    refine hU.trans ?_
    simp_rw [mul_assoc E, ← mul_sum]
    rw [right_layer_sum N (fun k => u k^2)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hE
  have hv' : (∑ z ∈ U, p z*|v (x z)^2-v (y z)^2|) ≤
      E*(∑ k ∈ range (N+1), v k^2) := by
    simp_rw [neg_sub_neg, abs_sub_comm] at hV
    refine hV.trans ?_
    simp_rw [mul_assoc E, ← mul_sum]
    rw [left_layer_sum N (fun k => v k^2)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hE
  calc
    _ ≤ ∑ z ∈ U, p z*(2*(|u (x z)^2-u (y z)^2|+|v (x z)^2-v (y z)^2|)) :=
      sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hs (x z) (y z)) (hp z hz)
    _ = 2*((∑ z ∈ U, p z*|u (x z)^2-u (y z)^2|)+(∑ z ∈ U, p z*|v (x z)^2-v (y z)^2|)) := by
      rw [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      have hsq : (∑ k ∈ range (N+1), u k^2) + (∑ k ∈ range (N+1), v k^2) =
          ∑ k ∈ range (N+1), w k^2 := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun k _ => by rw [hwu]; nlinarith only [hpun k]
      calc
        _ ≤ 2*(E*(∑ k ∈ range (N+1), u k^2)+E*(∑ k ∈ range (N+1), v k^2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hu' hv') (by norm_num)
        _ = _ := by rw [← mul_add,hsq]; ring

end Location
