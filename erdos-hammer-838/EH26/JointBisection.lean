module

public import EH26.JointGap

/-! Each decision discards one outer third. The interval width is
controlled independently of correctness, since the choices overlap. -/

@[expose] public section
namespace EH26.Joint
open EH25.Opt Erdos838.Core EH26.Cofinal EH26.Tail

def lo (b : Box) := (2*b.1 + b.2)/3
def hi (b : Box) := (b.1 + 2*b.2)/3

theorem thirds (b : Box) : 3*lo b = 2*b.1+b.2 ∧ 3*hi b = b.1+2*b.2 := by
  unfold lo hi
  rw [Rat.mul_comm 3, Rat.div_mul_cancel (by decide),
    Rat.mul_comm 3, Rat.div_mul_cancel (by decide)]
  exact ⟨rfl,rfl⟩

variable (t : Test) (a : Access t)

def next (b : Box) :=
  if h : lo b < hi b then
    if right t a (lo b) (hi b) h then (b.1,hi b) else (lo b,b.2)
  else b

theorem shift (b : Box) (w : b.1 < b.2) :
    (next t a b).1 < (next t a b).2 ∧
      3*((next t a b).2 - (next t a b).1) = 2*(b.2-b.1) := by
  have := thirds b
  rw [next,dif_pos (show lo b < hi b by grind)]
  split <;> simp only <;> grind

theorem keep (h : Lift) (s : Sound t) {b : Box} (e : Encloses Geo.tests b) :
    Encloses Geo.tests (next t a b) := by
  unfold next
  split
  · split
    next q => exact ⟨e.1,high_sound s (right_true q)⟩
    next q => exact ⟨low_sound h (right_false q),e.2⟩
  exact e

def rounds : Nat → Box
  | 0 => (1/8,1/2)
  | k+1 =>
    let b := next t a (rounds k)
    next t a b

theorem twice (k : Nat) : unitAt (k+1) * 2 = unitAt k := by
  have p : 0 < (↑(2^k : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  unfold unitAt
  rw [Nat.pow_succ,Rat.natCast_mul,Rat.natCast_ofNat]
  have h := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt p)
  have v := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt (Rat.mul_pos p (by decide : (0:Rat) < 2)))
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ p <;> grind

theorem narrow (k : Nat) :
    (rounds t a k).1 < (rounds t a k).2 ∧
    (rounds t a k).2 - (rounds t a k).1 < unitAt k := by
  induction k with
  | zero => simp only [rounds,unitAt]; decide +kernel
  | succ k ih =>
    have b := shift t a _ ih.1
    have c := shift t a _ b.1
    have u := twice k
    rw [rounds]
    exact ⟨c.1,by grind⟩

theorem encloses (h : Lift) (s : Sound t) (k : Nat) :
    Encloses Geo.tests (rounds t a k) := by
  induction k with
  | zero => exact ⟨Geo.eighth,Geo.halfBound⟩
  | succ k ih => exact keep t a h s (keep t a h s ih)

def bits (ε : Rat) := (1/ε).floor.toNat.log2+1

theorem fits {ε : Rat} (p : 0 < ε) : unitAt (bits ε) < ε := by
  let n := (1/ε).floor.toNat
  have u := Rat.lt_floor_add_one (1/ε)
  have v := Rat.intCast_le_intCast.mpr
    (show (1/ε).floor+1 ≤ ((2^bits ε : Nat):Int) by
      have h : n < 2^bits ε := Nat.lt_log2_self
      unfold n at h
      omega)
  rw [Rat.intCast_natCast,Rat.intCast_add,Rat.intCast_one] at v
  have w := (Rat.div_lt_iff p).mp
    (show 1/ε < (↑(2^bits ε : Nat):Rat) by generalize 2^bits ε = m at v ⊢; grind)
  exact (Rat.div_lt_iff (Rat.natCast_pos.mpr (Nat.pow_pos (by decide)) :
    0 < (↑(2^bits ε : Nat):Rat))).mpr (by grind)

def box (ε : Rat) := rounds t a (bits ε)

theorem chain (h : Lift) (s : Sound t) : Certified Geo.scale (box t a) :=
  ⟨fun _ _ => encloses t a h s _,fun ε p =>
    by have u := (narrow t a (bits ε)).2; have v := fits p; unfold box; grind⟩

end EH26.Joint
