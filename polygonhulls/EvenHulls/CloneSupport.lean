module

public import EvenHulls.ClonePacking

@[expose] public section
noncomputable section
namespace EvenHulls
open Real Finset
variable {m : ℕ}

def gridSupport (m : ℕ) (x : Point) : ℝ :=
  tan (alpha m) / 2 * ∑ i : Fin m, |dot (stepDir i) x|

def gridProjection (m : ℕ) (x : Point) (k : ℕ) : ℝ :=
  radius m * dot (unit (π/2 - alpha m + k * (π/m))) x

lemma clone_tan_pos (hm : 4 ≤ m) : 0 < tan (alpha m) := by
  obtain ⟨h,h'⟩ := alpha_bounds hm
  exact tan_pos_of_pos_of_lt_pi_div_two h h'

lemma gridProjection_sub (hm : 4 ≤ m) (x : Point) (k : ℕ) :
    gridProjection m x k - gridProjection m x (k+1) =
    tan (alpha m) * dot (unit (k * (π/m))) x := by
  have h : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have he : π/m = 2 * alpha m := by unfold alpha; field_simp
  let y := k * (π/m)
  have h₁ : π/2 - alpha m + k * (π/m) = π/2 + (y - alpha m) := by unfold y; ring
  have h₂ : π/2 - alpha m + ((k+1 : ℕ) : ℝ) * (π/m) = π/2 + (y + alpha m) := by
    unfold y; push_cast; rw [he]; ring
  unfold gridProjection
  rw [h₁,h₂]
  simp only [unit,dot,cos_pi_div_two,sin_pi_div_two,sin_sub,sin_add,
    cos_sub,cos_add,y,tan_eq_sin_div_cos,radius]
  ring

lemma gridProjection_add (hm : 4 ≤ m) (x : Point) (k : ℕ) :
    gridProjection m x (k+m) = -gridProjection m x k := by
  have h : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  unfold gridProjection
  rw [Nat.cast_add,add_mul,mul_div_cancel₀ _ h,← add_assoc,unit_pi]
  simp [dot]; ring

lemma gridSupport_ge (hm : 4 ≤ m) (x : Point) (k : ℕ) (hk : k ≤ m) :
    |gridProjection m x k| ≤ gridSupport m x := by
  let F := gridProjection m x
  have h : ∀ i, |F (i+1) - F i| = tan (alpha m) * |dot (unit (i * (π/m))) x| := by
    intro i
    unfold F
    rw [abs_sub_comm,gridProjection_sub hm,abs_mul,abs_of_pos (clone_tan_pos hm)]
  have h₁ := abs_sum_le_sum_abs (fun i => F (i+1) - F i) (range k)
  have h₂ := abs_sum_le_sum_abs (fun i => F (i+1) - F i) (Ico k m)
  rw [sum_range_sub] at h₁
  rw [sum_Ico_sub F hk,show F m = -F 0 by simpa [F] using gridProjection_add hm x 0] at h₂
  have hs := add_le_add h₁ h₂
  rw [sum_range_add_sum_Ico _ hk] at hs
  simp_rw [h] at hs
  rw [← mul_sum] at hs
  unfold gridSupport stepDir
  rw [Fin.sum_univ_eq_sum_range (fun i => |dot (unit (i * (π/m))) x|) m]
  change |F k| ≤ _
  apply abs_le.mpr
  constructor
  · linarith [neg_le_abs (F k - F 0), le_abs_self (-F 0 - F k)]
  · linarith [le_abs_self (F k - F 0), neg_le_abs (-F 0 - F k)]

lemma gridSupport_vertex (hm : 4 ≤ m) (x : Point) :
    dot (pathVertex m) x ≤ gridSupport m x := by
  have h := (le_abs_self _).trans (gridSupport_ge hm x 0 (Nat.zero_le _))
  simpa [gridProjection, dot, pathVertex, mul_add, mul_assoc] using h

lemma gridSupport_base (hm : 4 ≤ m) (i : Fin m) :
    base m ≤ gridSupport m (stepDir i) := by
  let k := i.val + (m+1)/2
  have h : |gridProjection m (stepDir i) k| ≤ gridSupport m (stepDir i) := by
    by_cases hk : k ≤ m
    · exact gridSupport_ge hm _ _ hk
    · rw [← Nat.sub_add_cancel (show m ≤ k by omega), gridProjection_add hm, abs_neg]
      exact gridSupport_ge hm _ _ (by unfold k; omega)
  apply le_trans _ h
  apply le_trans _ (neg_le_abs _)
  have h₁ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have he : π/m = 2 * alpha m := by unfold alpha; field_simp
  have he' : 2 * (m : ℝ) * alpha m = π := by unfold alpha; field_simp
  have hd : ∀ a b, dot (unit a) (unit b) = cos (a-b) := by
    intro a b; simp [dot,unit,cos_sub]
  unfold gridProjection stepDir base
  rw [hd]
  split
  next ho =>
    have hk : 2*(k : ℝ) = 2*i.val + m + 1 := by
      exact_mod_cast (show 2*k = 2*i.val + m + 1 by unfold k; omega)
    rw [he,show π/2 - alpha m + k * (2*alpha m) - i.val * (2*alpha m) = π by
      linarith [congrArg (fun t => t * alpha m) hk], cos_pi]
    simp
  next ho =>
    have hk : 2*(k : ℝ) = 2*i.val + m := by
      exact_mod_cast (show 2*k = 2*i.val + m by unfold k; omega)
    rw [he,show π/2 - alpha m + k * (2*alpha m) - i.val * (2*alpha m) = π - alpha m by
      linarith [congrArg (fun t => t * alpha m) hk], cos_pi_sub]
    obtain ⟨ha,hb⟩ := alpha_bounds hm
    have hc : 0 < cos (alpha m) := cos_pos_of_mem_Ioo ⟨by linarith,hb⟩
    unfold radius
    field_simp
    exact le_rfl

end EvenHulls
