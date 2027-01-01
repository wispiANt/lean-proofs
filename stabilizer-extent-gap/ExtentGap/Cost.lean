module
public import ExtentGap.Common

public section
namespace ExtentGap
variable {k j a b m r u : ℕ}

/-- A saving of u per column over a block of at least 10^19 r columns
absorbs all terms of order r m in each of the three rank estimates. -/
private theorem rank_saving {x : ℕ} (hx : 10^19*r ≤ x)
    (hm : 2*10^13 ≤ m) (hu : u = m/10^13) : 23*(r*m) ≤ x*u := by
  have he : m ≤ 2*10^13*u := by omega
  calc
    _ ≤ 23*(r*(2*10^13*u)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)
    _ = (23*(2*10^13)*r)*u := by ring
    _ ≤ x*u := Nat.mul_le_mul_right _ (by omega)

theorem low_cost (hr : 0 < r) (hk : 10^20*r ≤ k) (hm : k ≤ m)
    (hu : u = m/10^13) (hj : 3*k ≤ 4*j) (hj' : 8*j ≤ 7*k + 8) :
    ((k-j)*m+4*m+8*r*m+(k-j)) + (2*m+4*r*(2*m)+j*(m-u)) ≤ k*m := by
  have h := rank_saving (r := r) (x := j) (by omega) (by omega) hu
  have h₁ : (k-j)*m + j*m = k*m := by rw [← add_mul,Nat.sub_add_cancel (by omega : j ≤ k)]
  have h₂ : j*(m-u) + j*u = j*m := by rw [← mul_add,Nat.sub_add_cancel (by omega : u ≤ m)]
  have h₃ : m ≤ r*m := Nat.le_mul_of_pos_left _ hr
  rw [mul_assoc 8,show 4*r*(2*m) = 8*(r*m) by ring]
  omega

theorem high_cost (hr : 0 < r) (hk : 10^20*r ≤ k) (hm : k ≤ m)
    (hu : u = m/10^13) (hj : 3*k ≤ 4*j) (hj' : 8*j ≤ 7*k + 8) :
    (k-j)*(m-u) + (j*m+4*m+8*r*m+j) ≤ k*m := by
  have h := rank_saving (r := r) (x := k-j) (by omega) (by omega) hu
  have h₁ : (k-j)*m + j*m = k*m := by rw [← add_mul,Nat.sub_add_cancel (by omega : j ≤ k)]
  have h₂ : (k-j)*(m-u) + (k-j)*u = (k-j)*m := by
    rw [← mul_add,Nat.sub_add_cancel (by omega : u ≤ m)]
  have h₃ : m ≤ r*m := Nat.le_mul_of_pos_left _ hr
  rw [mul_assoc 8]
  omega

theorem mid_cost (hr : 0 < r) (hk : 10^20*r ≤ k) (hm : k ≤ m)
    (hu : u = m/10^13) (hab : k ≤ 10*(b-a)) (hb : b ≤ k) :
    (k-b)*(m+u) + ((b-a)*(m-m/10^8) + (a*m+4*m+8*r*m+a)) ≤ k*m := by
  have h := rank_saving (r := r) (x := b-a) (by omega) (by omega) hu
  have h₁ : (k-b)*m + ((b-a)*m + a*m) = k*m := by
    rw [← add_mul (b-a),Nat.sub_add_cancel (by omega : a ≤ b),← add_mul,Nat.sub_add_cancel hb]
  have h₂ : (b-a)*(m-m/10^8) + (b-a)*(m/10^8) = (b-a)*m := by
    rw [← mul_add,Nat.sub_add_cancel (Nat.div_le_self _ _)]
  have h₃ : m ≤ r*m := Nat.le_mul_of_pos_left _ hr
  have h₄ : (k-b)*u + (b-a)*u ≤ (b-a)*(m/10^8) := by
    rw [← add_mul]
    calc
      _ ≤ (11*(b-a))*u := Nat.mul_le_mul_right _ (by omega)
      _ = (b-a)*(11*u) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  rw [mul_assoc 8,mul_add (k-b)]
  omega

theorem scale_cost (hr : 1 ≤ r) (hk : 10^80*r ≤ k) (hm : m = (k+1)*r) :
    0 < k/10^20 ∧ m ≤ (k/10^20)^2 ∧ k ≤ m := by
  refine ⟨by omega,?_,?_⟩
  · calc
      m = (k+1)*r := hm
      _ ≤ (2*10^20*(k/10^20))*r := Nat.mul_le_mul_right _ (by omega)
      _ = (k/10^20)*(2*10^20*r) := by ring
      _ ≤ (k/10^20)^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
  · rw [hm]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hr)

end ExtentGap
