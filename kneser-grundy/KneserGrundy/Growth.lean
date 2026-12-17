module

public import KneserGrundy.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

public section
namespace KneserGrundy.Growth

theorem transfer {a b c d u v w z : ℕ} (h : a ≤ c)
    (ha : a*u = b*v) (hc : c*w = d*z) (hcomp : u*z ≤ w*v)
    (hv : 0 < v) (hz : 0 < z) : b ≤ d := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hv hz)
  calc
    b * (v*z) = a * (u*z) := by rw [← mul_assoc,← ha,mul_assoc]
    _ ≤ c * (w*v) := Nat.mul_le_mul h hcomp
    _ = d * (v*z) := by rw [← mul_assoc,hc,mul_assoc,mul_comm z]

theorem scale {a b u v : ℕ} (q : ℕ) (h : a*u = b*v) : q*a*u = q*b*v := by
  rw [mul_assoc,h,mul_assoc]

theorem grow1 (n k : ℕ) : n.choose k * (n+1) = (n+1).choose (k+1) * (k+1) := by
  rw [mul_comm,Nat.add_one_mul_choose_eq]

theorem grow2 (n k : ℕ) : n.choose k * ((n+1)*(n+2)) =
    (n+2).choose k * ((n+1-k)*(n+2-k)) := by
  rw [← mul_assoc,Nat.choose_mul_succ_eq,mul_right_comm,Nat.choose_mul_succ_eq]
  ring

theorem grow21 (n k : ℕ) : n.choose k * ((n+1)*(n+2)) =
    (n+2).choose (k+1) * ((n+1-k)*(k+1)) := by
  rw [← mul_assoc,Nat.choose_mul_succ_eq,mul_right_comm,grow1]
  ring

theorem grow31 (n k : ℕ) : n.choose k * ((n+1)*(n+2)*(n+3)) =
    (n+3).choose (k+1) * ((n+1-k)*(n+2-k)*(k+1)) := by
  rw [← mul_assoc,grow2,mul_right_comm,grow1]
  ring

theorem end_ratio (x : ℕ) :
    2 * (3*x+179).choose (x+52) ≤ (3*x+165).choose (x+63) := by
  induction x with
  | zero => simp only [mul_zero,zero_add]; rw [Nat.choose_eq_fast_choose]; decide +kernel
  | succ x ih =>
    have ha := scale 2 (grow31 (3*x+179) (x+52))
    have hc := grow31 (3*x+165) (x+63)
    rw [show 3*x+179+1-(x+52) = 2*x+128 by omega,
        show 3*x+179+2-(x+52) = 2*x+129 by omega] at ha
    rw [show 3*x+165+1-(x+63) = 2*x+103 by omega,
        show 3*x+165+2-(x+63) = 2*x+104 by omega] at hc
    rw [show 3*x.succ+179 = 3*x+179+3 by omega,show x.succ+52 = x+52+1 by omega,
        show 3*x.succ+165 = 3*x+165+3 by omega,show x.succ+63 = x+63+1 by omega]
    apply transfer ih ha hc _ (by positivity) (by positivity)
    apply Nat.le.intro (k := 594*x^4+158298*x^3+15545628*x^2+668663904*x+10650802176)
    ring

theorem end_size (x : ℕ) :
    (2*x+128).choose (x+64) ≤ (3*x+179).choose (x+52) := by
  induction x with
  | zero => simp only [mul_zero,zero_add]; rw [Nat.choose_eq_fast_choose]; decide +kernel
  | succ x ih =>
    have ha := grow21 (2*x+128) (x+64)
    have hc := grow31 (3*x+179) (x+52)
    rw [show 2*x+128+1-(x+64) = x+65 by omega] at ha
    rw [show 3*x+179+1-(x+52) = 2*x+128 by omega,
        show 3*x+179+2-(x+52) = 2*x+129 by omega] at hc
    rw [show 2*x.succ+128 = 2*x+128+2 by omega,show x.succ+64 = x+64+1 by omega,
        show 3*x.succ+179 = 3*x+179+3 by omega,show x.succ+52 = x+52+1 by omega]
    apply transfer ih ha hc _ (by positivity) (by positivity)
    apply Nat.le.intro (k := 11*x^5+3421*x^4+426067*x^3+26566979*x^2+829492122*x+10376360280)
    ring

theorem start_ratio {r : ℕ} (hr : 64 ≤ r) :
    2 * (2*r+2).choose 3 ≤ (r+3).choose (r-1) := by
  induction r, hr using Nat.le_induction with
  | base => rw [Nat.choose_eq_fast_choose]; decide +kernel
  | succ r hr ih =>
    have ha := scale 2 (grow2 (2*r+2) 3)
    have hc := grow1 (r+3) (r-1)
    rw [show 2*r+2+1-3 = 2*r by omega,show 2*r+2+2-3 = 2*r+1 by omega] at ha
    rw [show r-1+1 = r by omega] at hc
    rw [show 2*(r+1)+2 = 2*r+2+2 by omega,show r+1+3 = r+3+1 by omega,
      show r+1-1 = r by omega]
    apply transfer ih ha hc _ (by positivity) (by positivity)
    nlinarith [Nat.mul_le_mul_left r hr]

def good (r j : ℕ) : Prop :=
  2 * (2*r+j-1).choose j ≤ (r+2*j-3).choose (r-1)

def up (r j : ℕ) : Prop :=
  (2*r+j)*((2*j-1)*(2*j)) ≤ (r+2*j-2)*(r+2*j-1)*(j+1)

theorem up_down {r j : ℕ} (hr : 64 ≤ r) (hj : 3 ≤ j) (h : up r (j+1)) : up r j := by
  unfold up at *
  have hh := Nat.mul_le_mul_left j h
  zify [show 1 ≤ 2*j by omega,show 1 ≤ 2*(j+1) by omega,show 2 ≤ r+2*j by omega,
    show 2 ≤ r+2*(j+1) by omega,show 1 ≤ r+2*j by omega,show 1 ≤ r+2*(j+1) by omega] at hh ⊢
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < j+1 by omega)
  have hpos : 0 ≤ (4:ℤ)*j^2*r + 4*j*r + (r-1:ℤ)*(r-2) := by
    have hp : (0:ℤ) ≤ r-1 := by omega
    have hq : (0:ℤ) ≤ r-2 := by omega
    positivity
  linarith only [hh,hpos]

theorem neighbors {r j : ℕ} (hr : 64 ≤ r) (hj : 3 ≤ j) :
    (up r j → good r j → good r (j+1)) ∧ (¬up r j → good r (j+1) → good r j) := by
  have ha := scale 2 (grow1 (2*r+j-1) j)
  have hc := grow2 (r+2*j-3) (r-1)
  rw [show 2*r+j-1+1 = 2*r+j by omega] at ha
  rw [show r+2*j-3+1 = r+2*j-2 by omega,show r+2*j-3+2 = r+2*j-1 by omega,
    show r+2*j-2-(r-1) = 2*j-1 by omega, show r+2*j-1-(r-1) = 2*j by omega] at hc
  unfold up good
  rw [show 2*r+(j+1)-1 = 2*r+j by omega,show r+2*(j+1)-3 = r+2*j-1 by omega]
  constructor
  · exact fun hu h => transfer h ha hc hu (by omega) (Nat.mul_pos (by omega) (by omega))
  · intro hu h
    apply transfer h ha.symm hc.symm _ (by omega) (Nat.mul_pos (by omega) (by omega))
    rw [mul_comm (j+1),mul_comm ((2*j-1)*(2*j))]
    exact le_of_not_ge hu

theorem all_good {r j : ℕ} (hr : 64 ≤ r) (hj : 3 ≤ j) (hm : j ≤ r-12) :
    good r j := by
  have h₀ : good r 3 := by
    unfold good
    rw [show 2*r+3-1 = 2*r+2 by omega,show r+2*3-3 = r+3 by omega]
    exact start_ratio hr
  have h₁ : good r (r-12) := by
    unfold good
    rw [show 2*r+(r-12)-1 = 3*(r-64)+179 by omega,
        show r+2*(r-12)-3 = 3*(r-64)+165 by omega,show r-12 = r-64+52 by omega,
        show r-1 = r-64+63 by omega]
    exact end_ratio _
  by_cases hu : up r j
  · clear hm
    induction j,hj using Nat.le_induction with
    | base => exact h₀
    | succ j hj ih =>
      have h := up_down hr hj hu
      exact (neighbors hr hj).1 h (ih h)
  · induction hm using Nat.decreasingInduction with
    | self => exact h₁
    | of_succ j hjm ih =>
      exact (neighbors hr hj).2 hu (ih (by omega) (fun h => hu (up_down hr hj h)))

theorem block_ratio {n r j : ℕ} (hr : 64 ≤ r) (hn : 3*r ≤ n)
    (hj : 3 ≤ j) (hm : j ≤ r-12) :
    2 * (n-1-r+j).choose j ≤ (n-1-2*(r-j+1)).choose (r-1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show 3*r-1-r+j = 2*r+j-1 by omega,
      show 3*r-1-2*(r-j+1) = r+2*j-3 by omega]
    exact all_good hr hj hm
  | succ n hn ih =>
    let A := n-1-r+j
    let C := n-1-2*(r-j+1)
    rw [show n+1-1-r+j = A+1 by unfold A; omega,
      show n+1-1-2*(r-j+1) = C+1 by unfold C; omega]
    have hAC : C+1 ≤ A+1 := by unfold A C; omega
    apply transfer ih (scale 2 (Nat.choose_mul_succ_eq A j)) (Nat.choose_mul_succ_eq C (r-1))
      _ (by unfold A; omega) (by unfold C; omega)
    rw [Nat.mul_sub (A+1) (C+1) (r-1),Nat.mul_sub (C+1) (A+1) j,Nat.mul_comm (C+1) (A+1)]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul hAC (by omega : j ≤ r-1)) _

end KneserGrundy.Growth
