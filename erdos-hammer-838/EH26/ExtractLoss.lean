module

public import EH26.ExtractEntropy

/-! Uniform slack for loss of rare codes, finite entropy truncation,
and the strict power cuts. Write x = 1/k throughout. -/

@[expose] public section
namespace EH26.Extract
open Erdos838.Core EH25.Opt

def eta (k : Nat) := unit k * unit k * unit k
def target (k : Nat) := 1 - (3/2:Rat) * unit k - eta k
def testS (k : Nat) := 1 - (8/5:Rat) * unit k
def amp (k : Nat) := 1 + 2 * (unit k * unit k)
def discount (k : Nat) := 1 - unit k * unit k

variable {k : Nat}

theorem unit_bounds (hk : 8 ≤ k) : 0 < unit k ∧ 8*unit k ≤ 1 := by
  have a : (8:Rat) ≤ k := Rat.natCast_le_natCast.mpr hk
  have b : 0 < (k:Rat) := by grind
  have p : 0 < unit k := Rat.mul_pos (by decide) (Rat.inv_pos.mpr b)
  have e := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt p)
  have t : unit k * k = 1 := Rat.div_mul_cancel (Rat.ne_of_gt b)
  exact ⟨p,by grind⟩

theorem eta_pos (hk : 8 ≤ k) : 0 < eta k :=
  let h := (unit_bounds hk).1
  Rat.mul_pos (Rat.mul_pos h h) h

theorem slack (hk : 8 ≤ k) :
    4/5 ≤ testS k ∧ testS k < target k - 2*eta k ∧ 0 < discount k ∧ 0 ≤ amp k := by
  obtain ⟨p,u⟩ := unit_bounds hk
  have a := Rat.mul_le_mul_of_nonneg_left u (Rat.le_of_lt p)
  have b := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt p)
  have c := Rat.mul_pos p p
  have t := congrArg (fun y : Rat => y * unit k)
    (Rat.div_mul_cancel (a:=8) (b:=5) (by decide))
  have q := congrArg (fun y : Rat => y * unit k)
    (Rat.div_mul_cancel (a:=3) (b:=2) (by decide))
  unfold testS target eta discount amp
  grind

theorem price_bound (hk : 8 ≤ k) {j : Nat} (hj : 1 ≤ j) :
    price k j + 2*eta k ≤ amp k * price k j := by
  have e : (1:Rat) ≤ j := Rat.natCast_le_natCast.mpr hj
  have := Rat.mul_le_mul_of_nonneg_left e (Rat.le_of_lt (eta_pos hk))
  unfold price amp eta at *
  grind

private theorem estimate {x c t s : Rat} (px : 0 < x) (b : 8*x ≤ 1) (eq : 5*s = 5-8*x)
    (lo : 0 ≤ c) (hi : c ≤ 1/2) (p : 0 ≤ t) (h : t*(1-x*x) ≤ c + 2*(x*x*x)) :
    (1+2*(x*x))*t < (c+4*x)*s^2 := by
  have a := Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt px)
  have d := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt px)
  have sq := Rat.mul_pos px px
  have u := Rat.mul_le_mul_of_nonneg_left (show 64*(x*x) ≤ 1 by grind) p
  have tsmall : t ≤ 1 := by grind
  have e := Rat.mul_le_mul_of_nonneg_right tsmall (Rat.le_of_lt sq)
  have v := Rat.mul_le_mul_of_nonneg_right (show c+4*x ≤ 1 by grind) (Rat.le_of_lt px)
  have w := Rat.mul_nonneg (show 0 ≤ c+4*x by grind)
    (Rat.mul_nonneg (show 0 ≤ 1-s by grind) (show 0 ≤ 1-s by grind))
  have q := congrArg (fun y : Rat => (c+4*x)*y) eq
  rw [Rat.pow_succ,Rat.pow_one]
  grind

theorem strict_loss (hk : 8 ≤ k) {z t : Rat} (hz : 0 ≤ z) (p : 0 ≤ t)
    (h : t * discount k ≤ min z (1/2) + 2*eta k) :
    amp k * t < (z+4/(k:Rat))*(testS k)^2 := by
  obtain ⟨a,b⟩ := unit_bounds hk
  have e : 0 ≤ min z (1/2) ∧ min z (1/2) ≤ 1/2 ∧ min z (1/2) ≤ z := by
    change 0 ≤ (if z ≤ 1/2 then z else 1/2) ∧ (if z ≤ 1/2 then z else 1/2) ≤ 1/2 ∧
      (if z ≤ 1/2 then z else 1/2) ≤ z
    split <;> grind
  have eq : 5*testS k = 5-8*unit k := by
    have t := congrArg (fun y : Rat => y * unit k)
      (Rat.div_mul_cancel (a:=8) (b:=5) (by decide))
    unfold testS
    grind
  have v := estimate a b eq e.1 e.2.1 p h
  have w := Rat.mul_le_mul_of_nonneg_right e.2.2
    (Rat.pow_nonneg (n:=2) (show 0 ≤ testS k by have := (slack hk).1; grind))
  have j : 4/(k:Rat) = 4*unit k := by simp [unit,Rat.div_def]
  rw [j]
  unfold amp
  grind

theorem precision (hk : 8 ≤ k) :
    ∃ M : Nat, 0 < M ∧ ∀ m ≥ M, volumeError (cap k) m ≤ eta k := by
  obtain ⟨M,_,p,h⟩ := Log.huge (eta k) (2*(cap k : Rat)*10) (eta_pos hk) 0
  refine ⟨M,p,?_⟩
  intro m hm
  have e := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (show M ≤ m+1 by omega)) (Rat.le_of_lt (eta_pos hk))
  have pos := Rat.natCast_pos.mpr (Nat.succ_pos m)
  unfold volumeError radius
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  grind

end EH26.Extract
