module

public import Myers.ContinuumRadius

@[expose] public section

/-! Finite strip sums with two independent exponents. A horizontal
cut at the current slope realizes the dual formula for the unused area. -/
noncomputable section
namespace Myers.K7.Limit
open Finset

def strips (s t h : ℕ) (x : ℚ) := ∑ i ∈ range (h+1), dl s x i * R t (h-i)

theorem strips_min (s t h : ℕ) (x : ℚ) :
    strips s t h x = ∑ i ∈ range (h+1), min x (R s (h-i)) * w t i := by
  rw [← Zo_dl s h (fun i => (w t i:ℚ)) x]
  simp only [strips,R,w_succ,P,Nat.cast_sum]

theorem U_strips (o : Bool) (s h : ℕ) (x : ℚ) :
    U o s h x = strips s (s+o.toNat) h x := by
  rw [U,Z_symm,Z_sum,strips_min]
  exact sum_congr rfl fun i hi => by
    rw [coeff_top o s (show (R s i:ℚ) ≤ R s h by exact_mod_cast R_mono s (Nat.le_of_lt_succ (mem_range.mp hi))),mul_comm]

theorem top_eq (o : Bool) (s h : ℕ) :
    U o s h (R s h) = w (2*s+o.toNat+1) h := by
  cases o
  · exact Ue_top s h
  · exact Uo_top s h

theorem dl_at (s h : ℕ) (j : ℕ) : dl s (R s h) j = if j ≤ h then (w s j:ℚ) else 0 := by
  split
  next he => exact coeff_top false s (show (R s j:ℚ) ≤ R s h by exact_mod_cast R_mono s he)
  next he =>
    cases j with
    | zero => omega
    | succ j =>
      rw [dl,min_eq_left (show (R s h:ℚ) ≤ R s (j+1) by exact_mod_cast R_mono s (by omega : h ≤ j+1)),
        min_eq_left (show (R s h:ℚ) ≤ R s j by exact_mod_cast R_mono s (by omega : h ≤ j)),sub_self]

theorem strips_dual (s t h : ℕ) (x : ℚ) :
    ∃ y : ℚ, 0 ≤ y ∧ strips s t h (R s h) - strips s t h x = strips t s h y - x*y := by
  obtain ⟨i,hi⟩ := step_exists s h x
  rw [strips_min,strips_min,← sum_sub_distrib]
  by_cases he : i ≤ h
  · refine ⟨R t (h-i),by positivity,?_⟩
    have hz : ∑ j ∈ range (h+1), dl t (R t (h-i)) j = (R t (h-i) : ℚ) := by
      rw [dl_sum,min_eq_left]
      exact_mod_cast R_mono t (show h-i ≤ h by omega)
    rw [strips]
    conv_rhs => rhs;rhs;rw [← hz]
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [min_eq_right (show (R s (h-j):ℚ) ≤ R s h by exact_mod_cast R_mono s (show h-j ≤ h by omega)),
      dl_at]
    split
    next hji =>
      rw [min_eq_left (hi.2.2 _ (by omega) (by omega)).le]
      ring
    next hji => rw [min_eq_right (hi.2.1 _ (by omega))];ring
  · refine ⟨0,le_rfl,?_⟩
    rw [strips_min]
    simp only [min_eq_left (Nat.cast_nonneg _),zero_mul,sum_const_zero,mul_zero,sub_zero]
    refine sum_eq_zero fun j _ => ?_
    rw [min_eq_right (show (R s (h-j):ℚ) ≤ R s h by exact_mod_cast R_mono s (show h-j ≤ h by omega)),
      min_eq_right (hi.2.1 _ (by omega)),sub_self]

end Myers.K7.Limit
end
