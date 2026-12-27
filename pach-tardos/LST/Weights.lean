module

public import Mathlib.Tactic.LinearCombination
public import LST.Basic

@[expose] public section

open Finset
namespace LST
noncomputable section

def atom (p : ℝ) (m i : ℕ) := (m.choose i : ℝ) * p^(m-i) * (1-p)^i

theorem H_step (p : ℝ) (m i : ℕ) : H p m (i+1) = H p m i + atom p m (i+1) :=
  sum_range_succ _ _

theorem atom_pascal (p : ℝ) {m i : ℕ} (hi : i < m) :
    atom p (m+1) (i+1) = p * atom p m (i+1) + (1-p) * atom p m i := by
  unfold atom
  rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right, pow_succ (1-p),
    show m-i = m-(i+1)+1 by omega, pow_succ p]
  ring

theorem H_pascal (p : ℝ) {m i : ℕ} (hi : i < m) :
    H p (m+1) (i+1) = p * H p m (i+1) + (1-p) * H p m i := by
  induction i with
  | zero =>
    rw [H_step, atom_pascal p hi, H_step]
    simp [atom, H, pow_succ]
    ring
  | succ i ih =>
    rw [H_step, atom_pascal p hi, ih (by omega), H_step p m (i+1), H_step p m i]
    ring

theorem H_loss (p : ℝ) {m i : ℕ} (hi : i ≤ m) :
    H p (m+1) i = H p m i - (1-p) * atom p m i := by
  cases i with
  | zero => simp [H, atom, pow_succ]; ring
  | succ i =>
    rw [H_pascal p (by omega : i < m), H_step p m i]
    ring

theorem G_diff (p : ℝ) {t : ℕ} (ht : 1 ≤ t) (i : ℕ) :
    ((i : ℝ)+1) * (G p t (i+1) - G p t i) =
      atom p (t+2*i) i * (1-p) * (p * (t + 2*(i:ℝ) + 1) - (i+1)) := by
  let m := t+2*i
  have hi : i < m := by unfold m; omega
  have ratio : ((i : ℝ)+1) * p * atom p m (i+1) =
      atom p m i * (1-p) * ((t:ℝ)+i) := by
    have h := Nat.choose_succ_right_eq m i
    rw [show m-i = t+i by unfold m; omega] at h
    have h' : (m.choose (i+1) : ℝ) * (i+1) = m.choose i * ((t:ℝ)+i) := by
      exact_mod_cast h
    unfold atom
    rw [pow_succ (1-p), show m-i = m-(i+1)+1 by omega, pow_succ p]
    linear_combination p^(m-(i+1))*p*(1-p)^i*(1-p) * h'
  unfold G
  rw [show t+2*(i+1) = m+1+1 by unfold m; omega, H_pascal p (by omega : i < m+1),
    H_pascal p hi, H_loss p hi.le, H_step p m i]
  change ((i:ℝ)+1) * (_ - H p m i) = atom p m i * _ * _
  linear_combination p * ratio

theorem atom_pos {p : ℝ} (hp : 0 < p) (hq : p < 1) {i m : ℕ} (hi : i ≤ m) :
    0 < atom p m i := by
  have h := Nat.choose_pos hi
  have : 0 < 1-p := by linarith
  unfold atom
  positivity

theorem G_pos {p : ℝ} (hp : 0 < p) (hq : p < 1) (t i : ℕ) : 0 < G p t i := by
  have : 0 < 1-p := by linarith
  unfold G H
  exact sum_pos (fun k hk => atom_pos hp hq (by have := mem_range.mp hk; omega))
    (nonempty_range_iff.mpr (by omega))

theorem G_compare {p : ℝ} (hp : 0 < p) (hq : p < 1/2) {t : ℕ} (ht : 1 ≤ t)
    (i : ℕ) :
    (G p t i ≤ G p t (i+1) ↔ (i:ℝ)+1 ≤ p*(t+2*(i:ℝ)+1)) ∧
    (G p t (i+1) ≤ G p t i ↔ p*(t+2*(i:ℝ)+1) ≤ i+1) := by
  have ha := atom_pos hp (by linarith) (show i ≤ t+2*i by omega)
  have hc : 0 < atom p (t+2*i) i * (1-p) := mul_pos ha (by linarith)
  have hi : 0 < (i:ℝ)+1 := by positivity
  constructor
  · rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hi, G_diff p ht,
      mul_nonneg_iff_of_pos_left hc, sub_nonneg]
  · have mul_nonpos_iff_of_pos_left {a b : ℝ} (h : 0 < a) : a*b ≤ 0 ↔ b ≤ 0 := by
      constructor
      · intro he; by_contra! hne; exact (mul_pos h hne).not_ge he
      · exact mul_nonpos_of_nonneg_of_nonpos h.le
    rw [← sub_nonpos, ← mul_nonpos_iff_of_pos_left hi, G_diff p ht,
      mul_nonpos_iff_of_pos_left hc, sub_nonpos]

theorem wins_max {p : ℝ} (hp : 0 < p) (hq : p < 1/2) {t r : ℕ} (ht : 1 ≤ t) :
    Wins p t r ↔ ∀ j, G p t j ≤ G p t r := by
  constructor
  · intro hr j
    rcases le_total j r with hj | hj
    · suffices ∀ k, k ≤ r → G p t j ≤ G p t k ∨ k < j by
        exact (this r le_rfl).resolve_right (not_lt.mpr hj)
      intro k
      induction k with
      | zero =>
        intro _
        cases j with
        | zero => exact Or.inl le_rfl
        | succ j => exact Or.inr (by omega)
      | succ k ih =>
        intro hk
        rcases lt_trichotomy (k+1) j with e | e | e
        · exact Or.inr e
        · exact Or.inl (le_of_eq (congrArg (G p t) e.symm))
        have step := (G_compare hp hq ht k).1.mpr (by
          have hl : (k:ℝ)+1 ≤ r := by exact_mod_cast hk
          nlinarith only [hr.1, mul_nonneg (show 0 ≤ 1-2*p by linarith) (sub_nonneg.mpr hl)])
        exact Or.inl (((ih (by omega)).resolve_right (by omega)).trans step)
    · induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih =>
        apply le_trans _ ih
        apply (G_compare hp hq ht j).2.mpr
        have hl : (r:ℝ) ≤ j := by exact_mod_cast hj
        nlinarith only [hr.2, mul_nonneg (show 0 ≤ 1-2*p by linarith) (sub_nonneg.mpr hl)]
  · intro h
    refine ⟨?_, (G_compare hp hq ht r).2.mp (h _)⟩
    cases r with
    | zero =>
      have : (1:ℝ) ≤ t := by exact_mod_cast ht
      norm_num
      nlinarith
    | succ r =>
      push_cast
      linarith [(G_compare hp hq ht r).1.mp (h r)]

theorem wins_eq {p : ℝ} (hp : 0 < p) (hq : p < 1/2) {t r j : ℕ} (ht : 1 ≤ t)
    (hr : Wins p t r) : G p t j = G p t r ↔ Wins p t j := by
  rw [wins_max hp hq ht]
  have h := (wins_max hp hq ht).mp hr
  exact ⟨fun e k => (h k).trans e.ge, fun h' => le_antisymm (h _) (h' _)⟩
end
end LST
