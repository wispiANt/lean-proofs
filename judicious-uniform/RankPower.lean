module

public import EntropyFloor

@[expose] public section

open Set
noncomputable section
namespace AllColours.Bounded
def scaled (r : ℕ) (x : ℝ) := (1+x/r)^r

variable {l r h : ℕ} {x y : ℝ}

lemma base_pos (hr : 0 < (r:ℝ)) (hx : -(r:ℝ) < x) : 0 < 1+x/r := by
  have h := (lt_div_iff₀ hr).mpr (by linarith : -1*(r:ℝ) < x)
  linarith

lemma scaled_step (hr : 0 < (r:ℝ)) (hx : -(r:ℝ) < x) : scaled r x ≤ scaled (r+1) x := by
  let A := 1+x/r
  let B := 1+x/((r:ℝ)+1)
  have ha : 0 < A := base_pos hr hx
  have hb : 0 < B := by
    unfold B
    have h := (lt_div_iff₀ (by positivity : 0 < (r:ℝ)+1)).mpr (by linarith : -1*((r:ℝ)+1) < x)
    linarith
  have hh := one_add_mul_le_pow (by linarith [div_pos hb ha] : -2 ≤ B/A-1) r
  rw [add_sub_cancel,div_pow] at hh
  have hh' : 1 ≤ B*(1+r*(B/A-1)) := by
    rw [show B*(1+r*(B/A-1)) = 1 + x^2/(r*((r:ℝ)+1)^2*A) by
      field_simp
      unfold A B
      field_simp
      ring]
    exact le_add_of_nonneg_right (by positivity)
  have h1 := hh'.trans (mul_le_mul_of_nonneg_left hh hb.le)
  rw [← mul_div_assoc,← pow_succ',one_le_div (pow_pos ha _)] at h1
  simpa only [scaled,Nat.cast_add,Nat.cast_one,A,B] using h1

theorem scaled_mono (hl : 0 < l) (hr : l ≤ r) (hx : -(l:ℝ) < x) (hy : x ≤ y) :
    scaled l x ≤ scaled r y := by
  apply le_trans (b := scaled r x)
  · induction r,hr using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have h : (l:ℝ) ≤ n := by exact_mod_cast hn
      exact ih.trans (scaled_step (by exact_mod_cast hl.trans_le hn) (by linarith))
  have h : (l:ℝ) ≤ r := by exact_mod_cast hr
  exact pow_le_pow_left₀ (base_pos (by exact_mod_cast hl.trans_le hr : 0 < (r:ℝ)) (by linarith)).le
    (add_le_add le_rfl (div_le_div_of_nonneg_right hy (by positivity))) r

end AllColours.Bounded
