module

public import EH26.AltCuts
public import EH26.CellsDecay

/-! Integer grid parameters for the order-vector estimate. The use
of two nested integer logarithms avoids real power asymptotics. -/

@[expose] public section
namespace EH26.Cells.Grid
open Geo

theorem polynomial (a n : Nat) (hn : 2^(2^(a+40)) ≤ n) :
    a*(n.log2+3)^10 ≤ n := by
  let w := n.log2
  let x := w.log2
  have hw : 2^(a+40) ≤ w := log_large hn
  have hx : a+40 ≤ x := log_large hw
  have h : w + 3 ≤ 2^(x+3) := by
    have u : w < 2^(x+1) := Nat.lt_log2_self
    rw [Nat.pow_succ] at u
    rw [Nat.pow_add]; omega
  have small : a + (x+3)*10 ≤ w := by
    have sq := Alt.square_pow (a:=x) (by omega)
    have b := Nat.mul_le_mul_right x (show 11 ≤ x by omega)
    have p := Nat.log2_self_le (n:=w) (by have := Nat.pow_pos (n:=a+40) (show 0 < 2 by decide); omega)
    rw [Nat.pow_two] at sq
    change 2^x ≤ w at p
    omega
  have m := Nat.mul_le_mul (Nat.le_of_lt (power_growth a)) (Nat.pow_le_pow_left h 10)
  rw [← Nat.pow_mul,← Nat.pow_add] at m
  exact Nat.le_trans m (Nat.le_trans (Nat.pow_le_pow_right (by decide) small)
    (Nat.log2_self_le (by have := Nat.pow_pos (n:=2^(a+40)) (show 0 < 2 by decide); omega)))

def logL (L : Nat) := L.log2+2
def loglog (L : Nat) := (logL L).log2+2
def active (L : Nat) := (logL L)^9
def gridBits (B L : Nat) := 8*loglog L + 40*loglog L*(B+1)*(loglog L)^9
def largest (B L : Nat) := 2^gridBits B L
def vectors (B L : Nat) := (2*active L*largest B L+1)^2
def coefficient (B : Nat) := 38 + 80*(B+1)

theorem loglog_le (L : Nat) (hn : 2 ≤ L.log2) :
    loglog L ≤ L.log2.log2+3 := by
  have h : logL L ≤ L.log2*2 := by unfold logL; omega
  have t : (logL L).log2 < L.log2.log2 + 2 := by
    apply (Nat.log2_lt (by unfold logL; omega)).mpr
    rw [Nat.pow_succ]
    exact Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (by decide))
  unfold loglog; omega

theorem vector_bound (B L : Nat) : vectors B L ≤ 2^(coefficient B*(loglog L)^10) := by
  let t := loglog L
  have act : logL L ≤ 2^t := Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    (Nat.pow_le_pow_right (by decide) (by unfold t loglog; omega))
  have w : 1 ≤ active L*largest B L := Nat.mul_pos
    (Nat.pow_pos (by unfold logL; omega)) (Nat.pow_pos (by decide))
  have u : 2*active L*largest B L+1 ≤ 2^2*active L*largest B L := by
    rw [Nat.mul_assoc,Nat.mul_assoc]; omega
  have v := Nat.mul_le_mul_right (largest B L)
    (Nat.mul_le_mul_left (2^2) (Nat.pow_le_pow_left act 9))
  unfold largest at v
  rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add] at v
  have p := Nat.pow_le_pow_left (Nat.le_trans u v) 2
  rw [← Nat.pow_mul] at p
  apply Nat.le_trans p
  apply Nat.pow_le_pow_right (by decide)
  have ht : 1 ≤ t := by unfold t loglog; omega
  have st : t ≤ t^10 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right ht (show 1 ≤ 10 by decide)
  change (2+t*9+(8*t+40*t*(B+1)*t^9))*2 ≤ coefficient B * t^10
  have eq : 40*t*(B+1)*t^9 = 40*(B+1)*t^10 := by rw [Nat.pow_succ t 9]; grind
  rw [eq,coefficient,Nat.add_mul]
  grind

end EH26.Cells.Grid
