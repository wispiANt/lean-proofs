module

public import KneserGrundy.BoundsRect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace KneserGrundy.Finite

theorem fastMass_one {D : ℕ} (t k : ℕ) (hD : t+1 ≤ D) :
    fastMass D 1 k t = min k (t+1) := by
  induction D generalizing k t with
  | zero => omega
  | succ D ih =>
    rw [fastMass, ← Nat.choose_eq_fast_choose, Nat.choose_zero_right]
    split
    · rw [fastMass]
      omega
    cases t with
    | zero => simp; omega
    | succ t =>
      simp [ih t (k-1) (by omega)]
      omega

theorem double_choose_two (D : ℕ) : 2 * D.choose 2 = D * (D-1) := by
  rw [Nat.mul_comm, Nat.choose_succ_right_eq D 1, Nat.choose_one_right]

private theorem row_step {d t k x : ℕ} (hd : t+1 ≤ d)
    (hk : 2*(k+(d+1)) ≤ (d+2)*(d+1))
    (ih : k*(t+2)*(t+1) ≤ x*(d+1)*d) :
    (k+(d+1))*(t+3)*(t+2) ≤ (t+2+x)*(d+2)*(d+1) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d by omega)
  have h := Nat.mul_le_mul_left (t+2) (Nat.mul_le_mul_left (d-(t+1)) hk)
  have h' := Nat.mul_le_mul_left (d+2) ih
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hd
  rw [show d-(t+1) = z by omega] at h
  subst d
  linarith only [h, h']

theorem pair_mass_ratio {D t k : ℕ} (ht : t+2 ≤ D) (hk : k ≤ D.choose 2) :
    k*(t+2)*(t+1) ≤ fastMass D 2 k t * D * (D-1) := by
  have hc := Nat.mul_le_mul_left 2 hk
  rw [double_choose_two] at hc
  induction D generalizing k t with
  | zero => omega
  | succ d ih =>
    rw [fastMass, ← Nat.choose_eq_fast_choose, Nat.choose_one_right]
    simp only [Nat.add_sub_cancel]
    split
    next h =>
      rw [fastMass_one _ _ (by omega)]
      by_cases hkt : k ≤ t+1
      · rw [min_eq_left hkt]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) (by omega)
      · rw [min_eq_right (by omega), Nat.mul_right_comm k, Nat.mul_comm k,
          Nat.mul_right_comm (t+1)]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) h
    next h =>
      rw [Nat.choose_one_right, Nat.add_comm 1 t]
      cases t with
      | zero => simp; simpa [Nat.mul_comm k] using hc
      | succ t =>
        cases d with
        | zero => omega
        | succ d =>
          simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
          have hh : k-(d+1) ≤ (d+1).choose 2 := by
            rw [Nat.choose_succ_succ' (d+1) 1, Nat.choose_one_right] at hk
            change k ≤ d+1+(d+1).choose 2 at hk
            omega
          have h' := ih (t := t) (by omega) hh (by rw [← double_choose_two]; omega)
          simp only [Nat.add_sub_cancel] at h' hc
          have hs := row_step (d := d) (t := t) (k := k-(d+1)) (by omega)
            (by rw [Nat.sub_add_cancel (by omega)]; exact hc) h'
          rw [Nat.sub_add_cancel (by omega)] at hs
          exact hs

theorem pair_mass_min {D t : ℕ} (ht : t+2 ≤ D) (k : ℕ) :
    min k (t+1) ≤ fastMass D 2 k t := by
  cases D with
  | zero => omega
  | succ D =>
    rw [fastMass, ← Nat.choose_eq_fast_choose, Nat.choose_one_right]
    split
    · rw [fastMass_one _ _ (by omega)]
    rw [Nat.choose_one_right]
    omega

/-- Adding forced initial entries preserves the histogram of the residual pairs. -/
theorem fastMass_prefix {D k : ℕ} (hk : k ≤ D.choose 2) (d t : ℕ) :
    fastMass (D+d) (2+d) k t = fastMass D 2 k t := by
  have h (i : ℕ) : k ≤ (D+i).choose (2+i) := by
    induction i with
    | zero => exact hk
    | succ i ih =>
      rw [← Nat.add_assoc, ← Nat.add_assoc 2, Nat.choose_succ_succ']
      omega
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc 2, fastMass, ← Nat.choose_eq_fast_choose,
        ite_eq_left (h d), ih]

private theorem mass_square {D t k C W T : ℕ} (ht : t+2 ≤ D) (hk : 2 ≤ k) (hu : k ≤ D.choose 2)
    (hW : 1 ≤ W) (hs : 2*T ≤ (t+1)*((t+1)*W)) (hb : 2*C*C ≤ T*W)
    (hC : D*(D-1) ≤ C*(t+2)*(t+1)) :
    2*k ≤ fastMass D 2 k t * (fastMass D 2 k t * W) := by
  let x := fastMass D 2 k t
  have hx : min k (t+1) ≤ x := pair_mass_min ht k
  by_cases h : k ≤ T
  · by_cases h' : k ≤ t+1
    · rw [min_eq_left h'] at hx
      exact Nat.mul_le_mul (Nat.le_trans hk hx)
        (Nat.le_trans hx (by simpa using Nat.mul_le_mul_left x hW))
    · rw [min_eq_right (by omega)] at hx
      exact Nat.le_trans (Nat.mul_le_mul_left 2 h) (Nat.le_trans hs
        (Nat.mul_le_mul hx (Nat.mul_le_mul_right W hx)))
  have hratio : k ≤ C*x := by
    have hh : k*(t+2)*(t+1) ≤ x*D*(D-1) := pair_mass_ratio ht hu
    have h' := Nat.mul_le_mul_left x hC
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (t+2)*(t+1) from Nat.mul_pos (by omega) (by omega))
    linarith only [hh, h']
  have hpos : 0 < C := Nat.pos_of_ne_zero (by intro he; rw [he, Nat.zero_mul] at hratio; omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hpos hpos)
  calc
    2*k*(C*C) = k*(2*C*C) := by ring
    _ ≤ k*(k*W) := Nat.mul_le_mul_left k (Nat.le_trans hb (Nat.mul_le_mul_right W (by omega)))
    _ ≤ (C*x)*(C*x*W) := Nat.mul_le_mul hratio (Nat.mul_le_mul_right W hratio)
    _ = x*(x*W)*(C*C) := by ring

private theorem small_via {n r k t C W T : ℕ} (hr : 2 ≤ r) (hn : 3*r ≤ n)
    (hk : 2 ≤ k) (hu : k ≤ (n-r+1).choose 2) (ht : t+t < r)
    (hw : W ≤ (n-1-2*r-t-t).choose (n-3*r))
    (hW : 1 ≤ W) (hs : 2*T ≤ (t+1)*((t+1)*W)) (hb : 2*C*C ≤ T*W)
    (hC : (n-r+1)*(n-r+1-1) ≤ C*(t+2)*(t+1)) : 2*k ≤ B n r k k := by
  apply Nat.le_trans _ (rectangle_le hn le_rfl le_rfl ht k)
  unfold rectangle
  have h := fastMass_prefix hu (r-2) t
  rw [show n-r+1+(r-2) = n-1 by omega, show 2+(r-2) = r by omega] at h
  rw [h, ← Nat.choose_eq_fast_choose]
  exact Nat.le_trans (mass_square (by omega) hk hu hW hs hb hC)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw))

/-- For n = 3r, use equal end intervals with nearly half the available slack.
For n > 3r, leave space for sixteen completions and use a weaker fraction. -/
theorem small {n r k : ℕ} (hr : 64 ≤ r) (hn : 3*r ≤ n) (hm : n ≤ 4*r+1)
    (hk : 2 ≤ k) (hu : k ≤ (n-r+1).choose 2) : 2*k ≤ B n r k k := by
  by_cases he : n = 3*r
  · let t := (r-1)/2
    have ht : 31 ≤ t := by unfold t; omega
    apply small_via (C := 16) (W := 1) (T := 512) (t := t)
      (by omega) hn hk hu (by unfold t; omega)
    · exact Nat.choose_pos (by unfold t; omega)
    · decide
    · change 32*(32*1) ≤ _
      exact Nat.mul_le_mul (show 32 ≤ t+1 by omega) (Nat.mul_le_mul_right 1 (by omega : 32 ≤ t+1))
    · decide
    · calc
        _ ≤ (4*(t+1)+1)*(4*(t+1)) := Nat.mul_le_mul (by unfold t; omega) (by unfold t; omega)
        _ ≤ 16*(t+2)*(t+1) := by nlinarith
  · let t := (r-16)/2
    have ht : 24 ≤ t := by unfold t; omega
    apply small_via (C := 81) (W := 16) (T := 1024) (t := t)
      (by omega) hn hk hu (by unfold t; omega)
    · rw [Nat.choose_symm_of_eq_add (a := n-3*r) (b := r-1-t-t) (by unfold t; omega)]
      apply Nat.le_trans _ (Nat.choose_le_choose _
        (show r-t-t ≤ n-1-2*r-t-t by omega))
      rw [Nat.choose_symm_of_eq_add (a := r-1-t-t) (b := 1) (by unfold t; omega),
        Nat.choose_one_right]
      unfold t
      omega
    · decide
    · exact Nat.le_trans (show 2*1024 ≤ 24*(24*16) by decide)
        (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega)))
    · decide
    · calc
        _ ≤ (9*(t+1))*(9*(t+1)) := Nat.mul_le_mul (by unfold t; omega) (by unfold t; omega)
        _ ≤ 81*(t+2)*(t+1) := by nlinarith

end KneserGrundy.Finite
