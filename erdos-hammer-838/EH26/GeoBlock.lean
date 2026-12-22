module

public import EH26.GeoDyadic
public import EH26.GeoPascal

/-!
An m-level block contributes h bits of size when a Pascal row contains
a coefficient at least 2^h. A single iteration increases the logarithmic
chain product by at most m d + O(m²), for a base of size 2^d.
-/

@[expose] public section
namespace EH26.Geo.Pascal
open Erdos838.Geometry

theorem jump (d m h : Nat) (large : (m+1)*2^h ≤ 2^m) :
    g (2^(d+h)) ≤ g (2^d) * 2^(m*(d+m) + 4*m) := by
  obtain ⟨i,hi,w⟩ := wide large
  obtain ⟨xs,v,e,c⟩ := (g_spec (2^d)).1
  obtain ⟨zs,vz,ez,cu,ca⟩ := block (R:=d+m) v hi (by rw [e,Nat.pow_add]; exact Nat.le_refl _)
  have le : 2^(d+h) ≤ zs.length := by
    rw [ez,e,Nat.pow_add]
    exact Nat.mul_le_mul_left _ w
  apply Nat.le_trans (Nat.le_trans (g_mono le) (g_le vz))
  have t := Nat.mul_le_mul cu ca
  rw [Nat.mul_mul_mul_comm,← Nat.pow_add] at t
  have ex : i*(d+m) + 2*m + ((m-i)*(d+m) + 2*m) = m*(d+m) + 4*m := by
    have a := congrArg (· * (d+m)) (Nat.add_sub_of_le hi)
    rw [Nat.add_mul] at a
    omega
  rw [ex] at t
  rw [← c]
  exact t

def overhead (m : Nat) := m*m + 4*m + 1

theorem jump_log (d m h : Nat) (large : (m+1)*2^h ≤ 2^m) :
    (g (2^(d+h))).log2 ≤ (g (2^d)).log2 + m*d + overhead m := by
  have t := Nat.le_trans (jump d m h large) (Nat.mul_le_mul_right _
    (Nat.le_of_lt (Nat.lt_log2_self (n:=g (2^d)))))
  rw [← Nat.pow_add] at t
  have u := log_mono t
  rw [Nat.log2_two_pow,Nat.mul_add m] at u
  unfold overhead
  omega

def constant (m h : Nat) := 2*overhead m + 2*h*(h+3)

/-- Induction by steps of width h, with a quadratic expense in d.
Integer bit conventions absorb an extra unit per iteration. -/
theorem iterate (m h : Nat) (large : (m+1)*2^h ≤ 2^m) (pos : 0 < h) (d : Nat) :
    2*h*(g (2^d)).log2 ≤ m*d^2 + constant m h*d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases small : d < h
    · have v : d^2 + 3*d ≤ (h+3)*d := by
        have u := Nat.mul_le_mul_right d (Nat.le_of_lt small)
        rw [Nat.pow_two,Nat.add_mul]
        omega
      have w := Nat.mul_le_mul_left (2*h) (Nat.le_trans (log_power d) v)
      rw [← Nat.mul_assoc] at w
      unfold constant
      rw [Nat.add_mul (2*overhead m)]
      omega
    let a := d-h
    have e : d = a+h := by unfold a; omega
    have p := ih a (by unfold a; omega)
    have q := Nat.mul_le_mul_left (2*h) (jump_log a m h large)
    rw [Nat.mul_add (2*h),Nat.mul_add (2*h)] at q
    have eq : m*(a+h)^2 + constant m h*(a+h) =
        (m*a^2 + constant m h*a) + 2*h*(m*a) + 2*h*overhead m +
          (m*h^2 + 2*h*(h+3)*h) := by
      unfold constant
      grind
    rw [e,eq]
    omega

theorem enough {t : Nat} (ht : 5 ≤ t) : t*t+1 ≤ 2^t := by
  induction ht with
  | refl => decide
  | @step t ht ih =>
    have p := Nat.mul_le_mul_right t ht
    rw [Nat.pow_succ]
    have eq : (t+1)*(t+1) = t*t+2*t+1 := by grind
    rw [eq]
    omega

theorem parameters (t : Nat) (ht : 5 ≤ t) :
    ((t+1)*(t+1)+1)*2^((t+1)*t) ≤ 2^((t+1)*(t+1)) := by
  have v := Nat.mul_le_mul_right (2^((t+1)*t)) (enough (t:=t+1) (by omega))
  rwa [← Nat.pow_add,show t+1 + (t+1)*t = (t+1)*(t+1) by grind] at v

end EH26.Geo.Pascal
