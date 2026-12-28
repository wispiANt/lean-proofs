module

public import FixedProof.Corner.CalcRowB

@[expose] public section

/-! IVT near a rank with slope about `W`. -/
open Finset
namespace Corner

/-- IVT for a function with slope at least `W / 2` near `c` -/
theorem Nb.solve {r : ℕ} {M : ℝ} {P : Dat r} {m : ℕ} {D c T e : ℝ} (N : Nb M P m D c) (hM : 2 * M * P.h ≤ 1) (e0 : 0 ≤ e) (e3 : e ≤ 3)
    (hT : |T - P.F m D c| ≤ e * P.W m D c / 2) : ∃ c', |c' - c| ≤ e ∧ P.F m D c' = T := by
  have W0 := N.pos
  have up := N.slope (y := c) (y' := c + e) (by rw [sub_self, abs_zero]; norm_num) (by rw [add_sub_cancel_left, abs_of_nonneg e0]; exact e3)
  have dn := N.slope (y := c) (y' := c - e) (by rw [sub_self, abs_zero]; norm_num) (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg e0]; exact e3)
  rw [add_sub_cancel_left, abs_of_nonneg e0] at up
  rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg e0] at dn
  have k : M * P.h * P.W m D c * e ≤ 1 / 2 * P.W m D c * e := by gcongr; linarith
  have up := (abs_le.1 up).1; have dn := (abs_le.1 dn).2
  have hT := abs_le.1 hT
  have cont : ContinuousOn (P.F m D) (Set.Icc (c - e) (c + e)) := fun y hy =>
    (N.dF y (by rw [abs_le]; constructor <;> linarith [hy.1, hy.2])).1.continuousAt.continuousWithinAt
  obtain ⟨c', hc', hc⟩ := intermediate_value_Icc (by linarith) cont ⟨by linarith, by linarith⟩
  exact ⟨c', by rw [abs_le]; constructor <;> linarith [hc'.1, hc'.2], hc⟩

end Corner
