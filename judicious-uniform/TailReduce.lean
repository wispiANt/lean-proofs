module

public import TailData

@[expose] public section

open Set Real
noncomputable section
namespace TwoColours.Tail
open Entropy

def cut {r : ℕ} (C : Clock r) : Prices := fun j p =>
  if j = 0 then 1-C.h 0 else if j = 1 then 1-C.h (min p (1/2)) else 1-C.h p

variable {r : ℕ} {L : ℝ} (hr : 29929 ≤ r) (hl : 173 ≤ L) (he : L^2 = r)
variable (k : Knots r (3/8) (tailE r) L (0.8/L) 0)
include k in
lemma shape : Shape k.clock (clockRate k.clock) (cut k.clock) := by
  refine ⟨k.strip.data.anti,clockRate_nn _,?_⟩
  intro j _ p hp
  unfold cut
  split
  · exact sub_le_sub_left (k.clock.hm (by simp) (Ioo_subset_Icc_self hp) hp.1.le) _
  split
  · exact sub_le_sub_left (k.clock.hm ⟨le_min hp.1.le (by norm_num),
      (min_le_left _ _).trans hp.2.le⟩ (Ioo_subset_Icc_self hp) (min_le_left _ _)) _
  exact le_rfl

include hr hl he k in
theorem many : ManyTest k.clock (clockRate k.clock) (cut k.clock) k.strip.dh k.strip.m
    (1/(2*L)) (6/L) (32/(r:ℝ)) := by
  apply (many_data hr hl he k).test hr (k.strip.data.smooth (by omega))
  intro j hj p _
  simp [cut,show j ≠ 0 by omega,show j ≠ 1 by omega]

include hr hl he k in
theorem of_one {D : ℕ → ℝ}
    (one : OneTest k.clock (clockRate k.clock) (cut k.clock)
      k.strip.dh k.strip.data.dy k.strip.m D) : Weighted r :=
  weighted_of_tests (by omega) (shape k) (k.strip.data.smooth (by omega)) k.budget
    (clock_ceiling k.clock k.rank) (many hr hl he k) one

include hr in
theorem reduce (one : ∀ (L : ℝ), 173 ≤ L → L^2 = r →
    ∀ k : Knots r (3/8) (tailE r) L (0.8/L) 0,
    ∃ D, OneTest k.clock (clockRate k.clock) (cut k.clock)
      k.strip.dh k.strip.data.dy k.strip.m D) : Weighted r := by
  have hl : 173 ≤ √(r:ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num; exact_mod_cast hr
  have he := Real.sq_sqrt (Nat.cast_nonneg r)
  have k := knots hr hl he
  obtain ⟨_,h⟩ := one _ hl he k
  exact of_one hr hl he k h

end TwoColours.Tail
