module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace KatonaLower

noncomputable def atom (h j : ℕ) : ℝ := (h.choose j : ℝ) / 2^h

theorem atom_symm (h j : ℕ) (hj : j ≤ h) : atom h (h-j) = atom h j := by
  simp [atom, Nat.choose_symm hj]

theorem atom_nonneg (h j : ℕ) : 0 ≤ atom h j := by unfold atom; positivity

private theorem step (r : ℕ) :
    atom (2*(r+1)) (r+1) = ((2*(r:ℝ)+1)/(2*(r+1))) * atom (2*r) r := by
  have H := congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ r)
  simp only [Nat.centralBinom_eq_two_mul_choose] at H
  push_cast at H
  unfold atom
  rw [Nat.mul_add 2 r 1, Nat.mul_one] at H
  rw [Nat.mul_add, Nat.mul_one, pow_add]
  field_simp
  linarith

private theorem central (r : ℕ) (hr : 1 ≤ r) :
    1/(4*(r:ℝ)) ≤ atom (2*r) r ^ 2 ∧ atom (2*r) r ^ 2 ≤ 1/((r:ℝ)+1) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num [atom, Nat.choose]
  | succ r hr ih =>
    rw [step, mul_pow]
    push_cast
    have hp : (1:ℝ) ≤ r := by exact_mod_cast hr
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left ih.1 (sq_nonneg _))
      field_simp
      nlinarith
    · refine le_trans (mul_le_mul_of_nonneg_left ih.2 (sq_nonneg _)) ?_
      field_simp
      nlinarith

private theorem mode (h : ℕ) :
    atom h ((h+1)/2) = atom (2*((h+1)/2)) ((h+1)/2) := by
  by_cases he : h = 2*((h+1)/2)
  · exact congrArg (fun i => atom i ((h+1)/2)) he
  obtain ⟨r, rfl⟩ : ∃ r, h = 2*r+1 := ⟨h/2, by omega⟩
  rw [show (2*r+1+1)/2 = r+1 by omega, show 2*(r+1) = 2*r+1+1 by omega]
  unfold atom
  rw [Nat.choose_succ_succ' (2*r+1) r, Nat.choose_symm_half, pow_succ (2:ℝ) (2*r+1)]
  push_cast
  ring

theorem atom_upper (h j : ℕ) (hh : 0 < h) : atom h j ≤ Real.sqrt (2 / h) := by
  have hm : atom h j ≤ atom h ((h+1)/2) := by
    rw [show (h+1)/2 = h - h/2 by omega, atom_symm _ _ (by omega)]
    unfold atom
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_middle j h) (by positivity)
  refine hm.trans ?_
  rw [mode, Real.le_sqrt (atom_nonneg _ _) (by positivity)]
  refine (central _ (by omega)).2.trans ?_
  have H : (h:ℝ) ≤ 2*(((h+1)/2 : ℕ):ℝ) := by exact_mod_cast (show h ≤ 2*((h+1)/2) by omega)
  field_simp
  linarith

private theorem mode_lower (h : ℕ) (hh : 0 < h) :
    1/(2*Real.sqrt h) ≤ atom h ((h+1)/2) := by
  rw [mode]
  apply le_of_sq_le_sq _ (atom_nonneg _ _)
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ h)]
  refine le_trans ?_ (central _ (by omega)).1
  have H : (((h+1)/2 : ℕ):ℝ) ≤ h := by exact_mod_cast (show (h+1)/2 ≤ h by omega)
  norm_num
  have hp : 0 < ((h+1)/2 : ℕ) := by omega
  field_simp
  linarith

private theorem ratio (h i : ℕ) (hi : i < h) :
    atom h i = atom h (i+1) * (((i:ℝ)+1)/(h-(i:ℝ))) := by
  have H := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq h i)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hi.le, Nat.cast_add, Nat.cast_one] at H
  have hp : 0 < (h:ℝ)-i := sub_pos.mpr (by exact_mod_cast hi)
  unfold atom
  field_simp
  linarith

private theorem drift (h j i : ℕ) (hj : j < h) (hl : (h+1)/2 ≤ i) (hi : i < j) :
    ((i:ℝ)+1)/(h-(i:ℝ)) ≤
    Real.exp ((((i:ℝ)+1-h/2)^2 - ((i:ℝ)-h/2)^2)/(h-(j:ℝ))) := by
  have hip : 0 < (h:ℝ)-i := sub_pos.mpr (by exact_mod_cast hi.trans hj)
  have hjp : 0 < (h:ℝ)-j := sub_pos.mpr (by exact_mod_cast hj)
  have hle : (h:ℝ) ≤ 2*i := by exact_mod_cast (show h ≤ 2*i by omega)
  have hij : (i:ℝ) ≤ j := by exact_mod_cast hi.le
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [show ((i:ℝ)+1-h/2)^2 - ((i:ℝ)-h/2)^2 = 2*i+1-h by ring]
  calc
    _ = (2*(i:ℝ)+1-h)/(h-(i:ℝ)) + 1 := by field_simp; ring
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_left (by linarith) hjp (by linarith)) le_rfl

theorem atom_lower (h j : ℕ) (hh : 0 < h) (hl : (h:ℝ)/2 ≤ j) (hj : j < h) :
    Real.exp (-((j:ℝ) - h / 2)^2 / (h - (j:ℝ))) / (2 * Real.sqrt h) ≤ atom h j := by
  have hjp : 0 < (h:ℝ)-j := sub_pos.mpr (by exact_mod_cast hj)
  have hle : h ≤ 2*j := by exact_mod_cast (show (h:ℝ) ≤ 2*j by linarith)
  let f (i : ℕ) := ((i:ℝ)-h/2)^2/(h-(j:ℝ))
  have main (i : ℕ) (hi : (h+1)/2 ≤ i) (hij : i ≤ j) :
      1/(2*Real.sqrt h) ≤ atom h i * Real.exp (f i) := by
    induction i, hi using Nat.le_induction with
    | base =>
      refine (mode_lower h hh).trans (le_mul_of_one_le_right (atom_nonneg _ _) ?_)
      rw [Real.one_le_exp_iff]
      unfold f
      positivity
    | succ i hi ih =>
      have il : i < j := hij
      refine (ih il.le).trans ?_
      rw [ratio h i (il.trans hj), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (atom_nonneg _ _)
      refine (mul_le_mul_of_nonneg_right (drift h j i hj hi il) (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      unfold f
      push_cast
      ring
  rw [neg_div, Real.exp_neg, inv_eq_one_div, div_right_comm, div_le_iff₀ (Real.exp_pos _)]
  exact main j (by omega) le_rfl

end KatonaLower
