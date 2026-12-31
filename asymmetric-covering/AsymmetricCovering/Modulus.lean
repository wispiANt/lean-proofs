module
public import AsymmetricCovering.Parity
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-! The lifting modulus does not need to be prime. -/
public section
namespace AsymmetricCovering
open Finset

theorem lift_modulus (m L : ℕ) (hL : 0 < L) :
    ∃ q : ℕ, 1 < q ∧ L ≤ q ∧ q ≤ L + m.factorial ∧
      ∀ i j : Fin m, i ≠ j → IsUnit ((j.val : ZMod q) - (i.val : ZMod q)) := by
  let d := m.factorial
  let a := (L-1) / d + 1
  let q := 1 + d*a
  have hd : 0 < d := Nat.factorial_pos m
  have ha : 0 < a := Nat.succ_pos _
  have hm := Nat.mod_add_div (L-1) d
  have hl := Nat.mod_lt (L-1) hd
  have he : q = 1 + (d*((L-1)/d) + d) := by simp [q,a,Nat.mul_add]
  have hn : 1 < q := Nat.lt_add_of_pos_right (Nat.mul_pos hd ha)
  refine ⟨q,hn,by omega,by change q ≤ L + d; omega,?_⟩
  have hu (i j : Fin m) (h : i < j) : IsUnit ((j.val : ZMod q) - (i.val : ZMod q)) := by
    rw [← Nat.cast_sub (Fin.le_def.mp h.le),ZMod.isUnit_iff_coprime]
    have hdv : j.val - i.val ∣ d :=
      Nat.dvd_factorial (Nat.sub_pos_of_lt h) ((Nat.sub_le _ _).trans j.isLt.le)
    exact (Nat.coprime_add_iff_left (dvd_mul_of_dvd_left hdv a)).mpr (Nat.coprime_one_right _)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact hu _ _ h
  · simpa using (hu _ _ h).neg

end AsymmetricCovering
