module

public import CrossUniform.Orders

@[expose] public section

namespace CrossUniform.Orders

/-- The adjacent central ranks are the only maximizers. Integrality
enters in the split j ≤ v or v+1 ≤ j. -/
theorem central (j v : ℕ) :
    (j : ℚ)*(2*v+1-j) ≤ v*(v+1 : ℚ) ∧
    ((j : ℚ)*(2*v+1-j) = v*(v+1 : ℚ) → j = v ∨ j = v+1) := by
  rcases lt_trichotomy j v with hj | hj | hj
  · have h : (j : ℚ) < v := by exact_mod_cast hj
    have hpos := mul_pos (sub_pos.mpr h) (show 0 < (v : ℚ)+1-j by linarith)
    constructor
    · linarith
    · intro he; exfalso; linarith
  · subst j
    exact ⟨by linarith, fun _ => Or.inl rfl⟩
  rcases eq_or_lt_of_le (show v+1 ≤ j by omega) with he | he
  · subst j
    push_cast
    exact ⟨by linarith, fun _ => Or.inr rfl⟩
  have h : (v : ℚ)+1 < j := by exact_mod_cast he
  have hpos := mul_pos (sub_pos.mpr h) (show 0 < (j : ℚ)-v by linarith)
  constructor
  · linarith
  · intro he'; exfalso; linarith

/-- Ratio bound for a geometric step. The critical bound
is cleared of denominators and also applies when v = 0. -/
theorem exponential_ratio {m h R w : ℚ} {v : ℕ} (j : ℕ)
    (hm : m-h = 2*v+1) (hr : 1 < R) (hw : 0 < w)
    (hc : R*(v*(v+1 : ℚ)) ≤ (m-v)*(m-v-1)) :
    Ratio m h j w ((R-1)*w) ∧
    (gap m h j w ((R-1)*w) = 0 →
      (j = v ∨ j = v+1) ∧ R*(v*(v+1 : ℚ)) = (m-v)*(m-v-1)) := by
  have hs : (m-v)*(m-v-1) = m*h + v*(v+1 : ℚ) := by
    rw [show h = m-(2*v+1) by linarith]
    ring
  have hl := (central j v).1
  rw [← hm] at hl
  have hc' : v*(v+1 : ℚ)*(R-1) ≤ m*h := by linarith
  have hp := sub_pos.mpr hr
  have hd := mul_le_mul_of_nonneg_right hl hp.le
  constructor
  · unfold Ratio
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hd.trans hc') hw.le
  · intro hz
    unfold gap at hz
    have he : (j : ℚ)*(m-h-j)*(R-1) = m*h := by
      apply mul_right_cancel₀ hw.ne'
      linarith
    constructor
    · apply (central j v).2
      rw [← hm]
      apply mul_right_cancel₀ hp.ne'
      linarith
    · linarith

end CrossUniform.Orders
