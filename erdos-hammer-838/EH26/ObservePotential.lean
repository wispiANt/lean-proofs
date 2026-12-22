module

public import EH26.ObserveStage

/-! Piecewise-linear dyadic potential. Unlike rounding a logarithm
after each step, this pays for small gains without per-step error. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

namespace Potential
variable {x y w : Rat}

def level (x : Rat) := if h : ∃ j : Nat, 1 ≤ (2:Rat)^j*x then (Geo.least h).choose else 0
def line (j : Nat) (x : Rat) := (j:Rat)+1-(2:Rat)^j*x
def value (x : Rat) := line (level x) x

theorem crossing (h : 0 < x) : 1 ≤ (2:Rat)^(level x)*x ∧
    ∀ j : Nat, 1 ≤ (2:Rat)^j*x → level x ≤ j := by
  obtain ⟨n,_,_,u⟩ := EH25.Opt.Log.huge x 1 h 0
  have a := Rat.natCast_le_natCast.mpr (Nat.lt_two_pow_self (n:=n))
  rw [Rat.natCast_pow,Rat.natCast_ofNat,Nat.succ_eq_add_one,Rat.natCast_add,
    Rat.natCast_ofNat] at a
  have b := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt h)
  have e : ∃ j : Nat, 1 ≤ (2:Rat)^j*x := ⟨n,by grind⟩
  rw [level,dif_pos e]
  exact (Geo.least e).choose_spec

theorem lower (h : 0 < x) (j : Nat) : line j x ≤ value x := by
  obtain ⟨v,m⟩ := crossing h
  have diff (i : Nat) : line (i+1) x = line i x + 1 - (2:Rat)^i*x := by
    rw [line,line,Rat.natCast_add,Rat.natCast_ofNat,Rat.pow_succ]; grind
  unfold value
  by_cases b : j ≤ level x
  · obtain ⟨l,e⟩ := Nat.exists_eq_add_of_le b
    suffices ∀ r : Nat, j+r ≤ level x → line j x ≤ line (j+r) x from by
      rw [e]; exact this l (by omega)
    intro r
    induction r with
    | zero => exact fun _ => Rat.le_refl
    | succ r ih =>
      intro e'
      have c : ¬ 1 ≤ (2:Rat)^(j+r)*x := fun h' => by have := m _ h'; omega
      have := ih (by omega)
      rw [Nat.add_succ,diff]; grind
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge b)
  clear b
  induction l with
  | zero => exact Rat.le_refl
  | succ l ih =>
    have a := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (n:=2) (by decide)
      (Nat.le_add_right (level x) l))
    rw [Rat.natCast_pow,Rat.natCast_pow,Rat.natCast_ofNat] at a
    have := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt h)
    rw [Nat.add_succ,diff]; grind

theorem nn (h : 0 < x) (u : x ≤ 1) : 0 ≤ value x := by
  have e := lower h 0
  rw [line,Rat.pow_zero,Rat.one_mul,Rat.natCast_ofNat] at e
  grind

theorem upper (h : 0 < x) (j : Nat) (b : 1 ≤ (2:Rat)^j*x) : value x ≤ j := by
  obtain ⟨a,c⟩ := crossing h
  have := Rat.natCast_le_natCast.mpr (c _ b)
  unfold value line; grind

theorem step (hx : 0 < x) (hy : 0 < y) (u : w ≤ 1) (e : x ≤ y*w) :
    1-w + value y ≤ value x := by
  have a := lower hx (level y)
  have b := (crossing hy).1
  have c := Rat.mul_le_mul_of_nonneg_left e (Rat.pow_nonneg (n:=level y)
    (show (0:Rat) ≤ 2 by decide))
  have v := Rat.mul_le_mul_of_nonneg_right b (show 0 ≤ 1-w by grind)
  unfold value line at *
  grind

end Potential
end EH26.Observe
