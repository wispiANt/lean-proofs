module

public import Chains.Statement

/-! Small checks of the definitions. `triangle_mem` is also used in `Chains.Exists`. -/

@[expose] public section
namespace Chains
open Real

/-- Cells `v` and `v+1` share a vertex on each side of the step between them. -/
theorem shared_vertex (k : ℕ) (h : ℕ → ℤ) (v : ℕ) (hk : 5 ≤ k) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    pos k h (v, h v + ε) = pos k h (v+1, h v + k - ε) := by
  have hk0 : (k:ℝ) ≠ 0 := by positivity
  have hc : 0 < cos (ang k) := by
    apply cos_pos_of_mem_Ioo
    have h5 : (5:ℝ) ≤ k := by exact_mod_cast hk
    constructor
    · exact lt_of_lt_of_le (by linarith [pi_pos]) (show (0:ℝ) ≤ ang k by unfold ang; positivity)
    · unfold ang
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [pi_pos]
  have ha : ((h v + k - ε : ℤ) : ℝ) * ang k = (h v - ε) * ang k + π := by
    push_cast; unfold ang; field_simp; ring
  have hs : centre k h (v+1) = centre k h v + unit (h v * ang k) := Finset.sum_range_succ _ _
  simp only [pos, ha, hs]
  generalize centre k h v = P
  rcases hε with rfl | rfl <;> ext <;>
    simp only [unit, rad, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      cos_add_pi, sin_add_pi] <;> push_cast <;>
    simp only [add_mul, sub_mul, one_mul, neg_mul, cos_add, cos_sub, sin_add, sin_sub, cos_neg,
      sin_neg, sub_neg_eq_add] <;> field_simp <;> ring

/-- The counterclockwise unit square has doubled area 2. -/
example : area2 [(0,0), (1,0), (1,1), (0,1)] = 2 := by norm_num [area2, chain, det]

/-- The class is not empty: three corners of cell 0. -/
theorem triangle_mem (k m : ℕ) (hk : 5 ≤ k) :
    Polygon k m (fun i => i) [(0,1), (0,3), (0,5)] where
  word i _ := by simp
  corner := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp [Corner]
  mono := by simp
  three := by simp
  convex a b c h := by
    have := h.eq_of_length rfl
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, rfl⟩ := this
    have h5 : (5:ℝ) ≤ k := by exact_mod_cast hk
    have h0 : 0 < ang k := by unfold ang; positivity
    have h1 : 5 * ang k ≤ π := by
      unfold ang; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [pi_pos]
    have hr : 0 < rad k := by
      have : 0 < cos (ang k) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
      unfold rad; positivity
    have hs : 0 < sin (2 * ang k) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hc : cos (2 * ang k) < 1 := by
      have := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith : 2 * ang k ≤ π) (by linarith)
      rwa [cos_zero] at this
    have e3 : (3:ℝ) * ang k = ang k + 2 * ang k := by ring
    have e5 : (5:ℝ) * ang k = ang k + 2 * ang k + 2 * ang k := by ring
    have key : turn (pos k (fun i => i) (0,1)) (pos k (fun i => i) (0,3)) (pos k (fun i => i) (0,5))
        = 2 * rad k ^ 2 * sin (2 * ang k) * (1 - cos (2 * ang k)) := by
      simp only [turn, det, pos, centre, unit, Finset.range_zero, Finset.sum_empty, zero_add,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      push_cast
      rw [e3, e5, one_mul]
      simp only [cos_add, sin_add]
      have p1 := sin_sq_add_cos_sq (ang k)
      have p2 := sin_sq_add_cos_sq (2 * ang k)
      generalize cos (ang k) = a at *
      generalize sin (ang k) = b at *
      generalize cos (2 * ang k) = u at *
      generalize sin (2 * ang k) = w at *
      linear_combination (rad k ^ 2 * (2 * w * (1 - u))) * p1 +
        (rad k ^ 2 * w * (a ^ 2 + b ^ 2)) * p2
    rw [key]
    have : 0 < 1 - cos (2 * ang k) := by linarith
    positivity

end Chains
