module
public import SignBounds.FarTree
public import SignBounds.OpenSigns
public import SignBounds.LinearNear
public import SignBounds.PowerExponent
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

public section
namespace QuadraticSigns
namespace Certificate

theorem power_bound : spectrum.PowerBound := by
  intro v hv hv'
  let s := 15*(1-Real.cos (theta*v))
  obtain ⟨hp, hu, hs, he⟩ := exponent_bound v hv hv'
  rcases le_total (1-s) (1/512) with h|h
  · obtain ⟨hle,heq⟩ := power_near v hv hv' s rfl hp hu he h
    exact ⟨hle,fun hh => hs (heq hh)⟩
  · have hl : Far.unit 524288 ≤ 1-s := by
      rw [show Far.unit 524288 = 1/512 by norm_num [Far.unit,Far.D]]
      exact h
    have hh : 1-s ≤ Far.unit Far.D := by rw [Far.ud]; exact sub_le_self _ hp.le
    have ht := Far.covered (s := s) (v := v) rfl hp he hl hh
    exact ⟨ht.le,fun hh => False.elim (ht.ne hh)⟩

theorem linear_box (n : ℕ) : LinearBox n := linear_box_of_power power_bound
end Certificate

variable {n : ℕ}

theorem neg_nonzero (B : Mat n) (hn : ∃ x, centered B x ≠ 0) :
    ∃ x, centered (-B) x ≠ 0 := by
  simpa [neg_centered] using hn

theorem strictSignsCore (B : Mat n) (hs : (∀ i j, B i j = B j i)) (hn : ∃ x, centered B x ≠ 0) :
    1/8 ≤ prob (fun x => centered B x > 0) ∧
    1/8 ≤ prob (fun x => centered B x < 0) := by
  have _symmetry := hs
  refine ⟨open_lower (Certificate.linear_box n) B hn, ?_⟩
  simpa only [neg_centered, gt_iff_lt, neg_pos] using
    open_lower (Certificate.linear_box n) (-B) (neg_nonzero B hn)

theorem equalitySignsCore (B : Mat n) (hs : (∀ i j, B i j = B j i)) (hn : ∃ x, centered B x ≠ 0) :
    (prob (fun x => centered B x > 0) = 1/8 ↔ extremal (centered B)) ∧
    (prob (fun x => centered B x < 0) = 1/8 ↔ extremal (fun x => -centered B x)) := by
  have _symmetry := hs
  refine ⟨open_eq (Certificate.linear_box n) B hn, ?_⟩
  have eq : centered (-B) = fun x => -centered B x := funext (neg_centered B)
  simpa only [eq, gt_iff_lt, neg_pos] using
    open_eq (Certificate.linear_box n) (-B) (neg_nonzero B hn)

end QuadraticSigns
