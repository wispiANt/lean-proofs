module

public import EF.Steps

@[expose] public section
open Finset
namespace EF.Steps
open ThreeWise (z z_bound z_delta z_half z_nonneg z_mix z_count z_avoid S_pos)
variable {n a d j r t : ℕ}

theorem successive {H : ℕ} (hn : 3*a+2 ≤ d)
    (coef : H*(a+1)+2*j*a+4 ≤ 2*(d-a)) :
    z (d+1) (a+1)*(1-z (d+1) (a+1))^(H+1)*(1-z (d+1) a)^j <
      z d (a+1)*(1-z d (a+1))^H*(1-z d a)^(j+1) := by
  have dp : 0 < d := by omega
  have dr : (0:ℝ) < d := by exact_mod_cast dp
  have ad : (a:ℝ) < d := by exact_mod_cast (show a < d by omega)
  have h := z_delta hn
  have gap : 0 < z d (a+1)-z d a := by
    exact pos_of_mul_pos_left (by linarith : 0 < (z d (a+1)-z d a)*d) dr.le
  have ep : 0 < z (d+1) (a+1) :=
    pos_of_mul_pos_left ((z_count d a).trans_gt (S_pos _ _)) (S_pos _ _).le
  have hf : 0 ≤ z d a-z (d+1) a ∧ z d a-z (d+1) a ≤ 2*z (d+1) a*(z d (a+1)-z d a) := by
    cases a with
    | zero => simp
    | succ a =>
      have h1 := z_mix dp a
      have h2 := z_delta (show 3*a+2 ≤ d by omega)
      have lo : 0 ≤ z d (a+1)-z d a := by nlinarith
      have hi : z d (a+1)-z d a ≤ 2*(z d (a+1+1)-z d (a+1)) := by
        apply le_of_mul_le_mul_right _ dr
        linarith
      exact ⟨by linarith only [h1,mul_nonneg (z_nonneg (d+1) (a+1)) lo],
        by linarith only [h1,mul_le_mul_of_nonneg_left hi (z_nonneg (d+1) (a+1))]⟩
  refine scalar ep (by linarith [z_half (show 2*(a+1) ≤ d+1 by omega) (by omega)])
    (by linarith [z_half (show 2*a ≤ d+1 by omega) (by omega)])
    (Nat.cast_nonneg a) (sub_pos.mpr ad)
    (by linarith [z_half (show 2*(a+1) ≤ d by omega) dp]) gap h.2 ?_ hf.1 hf.2 ?_ ?_ ?_
  · linarith only [z_mix dp a]
  · simpa using z_bound (Nat.succ_pos d) (a+1)
  · simpa using z_bound (Nat.succ_pos d) a
  · rw [← Nat.cast_sub (show a ≤ d by omega)]
    exact_mod_cast coef

def val (r t a j : ℕ) :=
  let m := t+r*(a+1)-j
  (2^r)^j * ThreeWise.S m a ^ j * ThreeWise.S m (a+1) ^ (r-j)

noncomputable def ratio (r t a j : ℕ) :=
  let m := t+r*(a+1)-j
  z m (a+1)*(1-z m (a+1))^(r-j-1)*(1-z m a)^j

theorem val_pos (r t a j : ℕ) : (0:ℝ) < val r t a j := by
  unfold val
  dsimp only
  have hp := ThreeWise.S_positive (t+r*(a+1)-j) a
  have hq := ThreeWise.S_positive (t+r*(a+1)-j) (a+1)
  positivity

theorem transition (hj : j < r) :
    (val r t a (j+1):ℝ) = val r t a j * (2^r * ratio r t a j) := by
  let m := t+r*(a+1)-(j+1)
  have eq : t+r*(a+1)-j = m+1 := by unfold m;rw [Nat.mul_add,Nat.mul_one];omega
  unfold val ratio
  dsimp only
  rw [eq,show t+r*(a+1)-(j+1) = m from rfl]
  push_cast
  let h := r-j-1
  have ej : r-(j+1) = h := by unfold h;omega
  rw [ej,← z_count m a,← z_avoid m (a+1)]
  -- Split off the cap that is decreased this step.
  rw [show (z (m+1) (a+1) * ThreeWise.S (m+1) (a+1))^(j+1) =
      (ThreeWise.S m a:ℝ)^j * (z (m+1) (a+1) * ThreeWise.S (m+1) (a+1)) by
      rw [z_count,pow_succ]]
  rw [← z_avoid m a,show r-j = h+1 by unfold h;omega,
    show h+1-1 = h by omega,pow_succ (2^r:ℝ),mul_pow,mul_pow,pow_succ _ h]
  ring

theorem ratios_increase (hr : 3 ≤ r) (ht : 1 ≤ t) (hj : j+2 ≤ r) :
    ratio r t a j < ratio r t a (j+1) := by
  let d := t+r*(a+1)-(j+1)
  let H := r-j-2
  have hd : d = t+r*a+H+1 := by unfold d H; rw [Nat.mul_add,Nat.mul_one];omega
  have he : t+r*(a+1)-j = d+1 := by rw [hd,Nat.mul_add,Nat.mul_one];unfold H;omega
  have hn : 3*a+2 ≤ d := by have := Nat.mul_le_mul_right a hr;omega
  have hcoef : H*(a+1)+2*j*a+4 ≤ 2*(d-a) := by
    have h : r*a = H*a+j*a+2*a := by
      rw [← Nat.add_mul,← Nat.add_mul,show H+j+2 = r by unfold H;omega]
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
    have := Nat.mul_le_mul_left H (show 0 ≤ a by omega)
    omega
  unfold ratio
  dsimp only
  rw [he,show r-j-1 = H+1 by unfold H;omega,
    show r-(j+1)-1 = H by unfold H;omega]
  exact successive hn hcoef
end EF.Steps
