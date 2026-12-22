module

public import EH26.BandBudget
public import EH26.BandColor

/-! Pay for the discrete greedy colors and the common path word.
The threshold is only used for existence at sufficiently large d. -/

@[expose] public section
namespace EH26.Band
open Geo Splice

def threshold (m : Nat) := 16*m*m + 2^(2*(32*m)+5)

variable {m d : Nat}

theorem ready (hm : 256 ≤ m) (hd : threshold m ≤ d) :
    16 ≤ d ∧ 8*m ≤ d ∧ 3*m*m ≤ d ∧ 32*m*(d.log2+1) ≤ d := by
  unfold threshold at hd
  have t : 16*m*m ≤ d := Nat.le_trans (Nat.le_add_right ..) hd
  have a := Nat.mul_le_mul_right (16*m) (show 1 ≤ m by omega)
  have b : 16*m*m = 16*(m*m) := by grind
  have c : m*(16*m) = 16*(m*m) := by grind
  have e : 3*m*m = 3*(m*m) := by grind
  refine ⟨by omega,by omega,by omega,slow _ _ (by omega)⟩

theorem width_bounds (hm : 256 ≤ m) (hd : threshold m ≤ d) :
    0 < d/(2*m) ∧ 2*m*(d/(2*m)) ≤ d ∧ 3*d ≤ 4*(2*m*(d/(2*m))) := by
  have a := (ready hm hd).2.1
  have l := Nat.mul_div_le d (2*m)
  have r := Nat.lt_mul_div_succ d (show 0 < 2*m by omega)
  rw [Nat.mul_succ] at r
  exact ⟨(Nat.le_div_iff_mul_le (by omega)).mpr (by omega),l,by omega⟩

theorem small (G : Grid) (hm : 256 ≤ G.m) (hd : threshold G.m ≤ d)
    (top : G.p.top ≤ d^2 + 3*d + 1) (ew : G.w = d/(2*G.m)) :
    G.q * G.m * G.m ≤ 2*d := by
  obtain ⟨hd',_,big,_⟩ := ready hm hd
  have room := (width_bounds hm hd).2.2
  rw [← ew] at room
  let r := G.p.top / G.stride
  have h : r * G.stride ≤ d^2 + 3*d + 1 :=
    Nat.le_trans (Nat.div_mul_le_self ..) top
  have t := Nat.mul_le_mul_left (r*G.m*G.m) room
  have b : r*G.m*G.m*(4*(2*G.m*G.w)) = 4*(r*G.stride) := by
    unfold Grid.stride Grid.span
    grind
  rw [b] at t
  have u := Nat.mul_le_mul_right d big
  have z := Nat.mul_le_mul_right d hd'
  change (r+1)*G.m*G.m ≤ 2*d
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3*d by omega)
  grind

def digits (m : Nat) := (m.log2+1)*3 + 2

theorem alphabet (hm : 256 ≤ m) : 2*m^3+1 ≤ 2^(digits m) ∧ 4*digits m ≤ m := by
  have b := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n:=m))) 3
  have p : 1 ≤ m^3 := Nat.pow_pos (by omega)
  have t : 8 ≤ m.log2 := log_large hm
  have aux (i : Nat) : 12*(8+i)+20 ≤ 2^(8+i) := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [← Nat.add_assoc,Nat.pow_succ]
      omega
  have a := aux (m.log2-8)
  rw [Nat.add_sub_of_le t] at a
  have r := Nat.log2_self_le (n:=m) (by omega)
  unfold digits
  rw [Nat.pow_add,Nat.pow_mul]
  omega

theorem colorSize (d w : Nat) (hd : 16 ≤ d) :
    (colors (d^2+3*d) w).log2 ≤ w + 2*d.log2 + 16 := by
  have a := Nat.mul_le_mul_right d hd
  rw [← Nat.pow_two] at a
  have b := log_mono (show d^2+3*d+1 ≤ 4*d^2 by omega)
  have c := log_product 4 (d^2)
  have e := square_bits d
  have f := log_product 4 (d^2+3*d+1)
  have g := log_product (4*(d^2+3*d+1)) (2^w)
  rw [Nat.log2_two_pow] at g
  unfold colors
  rw [show Nat.log2 4 = 2 by decide] at c f
  omega

theorem kept {w q y z : Nat} (hm : 256 ≤ m) (hd : threshold m ≤ d)
    (small : q*m*m ≤ 2*d) (ew : w = d/(2*m))
    (col : 2^d ≤ colors (d^2+3*d) w * y)
    (bins : y ≤ (2*m^3+1)^q*z) :
    d*m ≤ z.log2*m + 2*d := by
  obtain ⟨l,_,_,r⟩ := ready hm hd
  obtain ⟨a,b⟩ := alphabet hm
  have e := Nat.le_trans bins (Nat.mul_le_mul_right z (Nat.pow_le_pow_left a q))
  rw [← Nat.pow_mul] at e
  have f := Nat.le_trans (log_mono e) (log_product _ _)
  rw [Nat.log2_two_pow] at f
  have g := Nat.le_trans (log_mono col) (log_product _ _)
  rw [Nat.log2_two_pow] at g
  have c := colorSize d w l
  have t := Nat.mul_le_mul_right (q*m) b
  have u := (width_bounds hm hd).2.1
  rw [← ew] at u
  have x := Nat.mul_le_mul_right m
    (show d ≤ z.log2 + w + digits m*q + 2*d.log2 + 20 by omega)
  grind

end EH26.Band
