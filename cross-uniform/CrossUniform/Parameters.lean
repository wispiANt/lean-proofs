module

public import CrossUniform.Optimal

@[expose] public section

namespace CrossUniform

/-- Parameters for the two orders. The strict upper inequality chooses
the larger index when both are optimal. -/
structure Split (n k t s r u : ℕ) : Prop where
  rank : k = t+s+r
  total : n = t+2*s+u+2*r
  pos : 1 ≤ u
  lower : s*(u-1) ≤ (r+1)*(t-1)
  upper : r*(t-1) < (s+1)*(u-1) ∨ (u = 1 ∧ r = 0)

variable {n k t s r u : ℕ}

theorem split_exists (ht : 1 ≤ t) (hk : t ≤ k) (hn : 2*k < n+t)
    (hx : ¬ (t = 1 ∧ n = 2*k)) : ∃ s r u, Split n k t s r u := by
  let u := n+t-2*k
  let d := k-t
  let p := (t-1)*(d+1)
  let q := (t-1)+(u-1)
  have hu : 1 ≤ u := by unfold u; omega
  have hq : 0 < q := by unfold q u; omega
  let s := min d (p/q)
  have sd : s ≤ d := min_le_left _ _
  let r := d-s
  have hr : d = s+r := by unfold r; omega
  refine ⟨s,r,u,?_,?_,hu,?_,?_⟩
  · unfold d at hr; omega
  · unfold d at hr; unfold u; omega
  · have hl := (Nat.le_div_iff_mul_le hq).mp (show s ≤ p/q from min_le_right _ _)
    unfold p q at hl
    rw [hr] at hl
    nlinarith
  · by_cases e : u = 1
    · right
      refine ⟨e,?_⟩
      have he : p/q = d+1 := by
        have heq : q = t-1 := by unfold q; omega
        unfold p
        rw [← heq,Nat.mul_div_cancel_left _ hq]
      unfold r s
      omega
    left
    by_cases h : s = d
    · have er : r = 0 := by omega
      rw [er,zero_mul]
      exact Nat.mul_pos (by omega) (by omega)
    have es : s = p/q := min_eq_right (by unfold s at h; omega)
    have hl := (Nat.div_lt_iff_lt_mul hq).mp (show p/q < s+1 by omega)
    unfold p q at hl
    rw [hr] at hl
    nlinarith

theorem Split.opt (h : Split n k t s r u) (ht : 1 ≤ t) : optimal n k t s := by
  obtain ⟨hr,hn,hu,hl,hh⟩ := h
  have ht' : r*(t-1) ≤ (s+1)*(u-1) := by
    rcases hh with e|⟨e,f⟩
    · exact e.le
    · simp [f]
  unfold optimal
  dsimp only
  rw [show k-t = s+r by omega,show n+t-2*k = u by omega,
    show t+u-2 = (t-1)+(u-1) by omega]
  refine ⟨by omega,?_,?_⟩ <;> nlinarith

theorem Split.ratios (h : Split n k t s r u) (ht : 1 ≤ t)
    (hx : ¬(t = 1 ∧ n = 2*k)) :
    (s+1)*(r+1) < (t+s)*(u+r) ∧
    s*(u+r) ≤ (r+1)*(t+s-1) ∧
    (0 < r → r*(t+s) < (s+1)*(u+r-1)) := by
  obtain ⟨hr,hn,hu,hl,hh⟩ := h
  have he : t > 1 ∨ u > 1 := by omega
  refine ⟨?_,?_,?_⟩
  · rcases he with e|e
    · exact (Nat.mul_lt_mul_of_pos_right (by omega : s+1 < t+s) (by omega : 0 < r+1)).trans_le
        (Nat.mul_le_mul_left _ (by omega))
    · exact (Nat.mul_lt_mul_of_pos_left (by omega : r+1 < u+r) (by omega : 0 < s+1)).trans_le
        (Nat.mul_le_mul_right _ (by omega))
  · rw [show u+r = (u-1)+(r+1) by omega,show t+s-1 = t-1+s by omega]
    nlinarith
  · intro hpos
    have h' := hh.resolve_right (by omega)
    rw [show t+s = (t-1)+(s+1) by omega,show u+r-1 = u-1+r by omega]
    nlinarith

end CrossUniform
