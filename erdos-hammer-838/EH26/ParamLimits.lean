module

public import EH26.CellsLoss
public import EH26.RegisterReady

/-! Rational eventual inequalities for the integer schedule. -/

@[expose] public section
namespace EH26.Param
open EH25.Opt Cells.Grid

def Eventually (P : Nat → Prop) := ∃ D, ∀ d ≥ D, P d

variable {P Q : Nat → Prop}

theorem Eventually.and (h : Eventually P) (g : Eventually Q) :
    Eventually (fun d => P d ∧ Q d) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,g⟩ := g
  exact ⟨a+b, fun d hd => ⟨h d (by omega), g d (by omega)⟩⟩

theorem Eventually.map (h : Eventually P) (f : ∀ d, P d → Q d) : Eventually Q := by
  obtain ⟨a,h⟩ := h
  exact ⟨a, fun d hd => f d (h d hd)⟩

theorem grows (n : Nat) :
    Eventually fun d => n ≤ d ∧ n ≤ logL d ∧ n ≤ loglog d := by
  refine ⟨2^(2^n), fun d h => ?_⟩
  have a := Geo.log_large h
  have b := Geo.log_large (show 2^n ≤ logL d by unfold logL; omega)
  have := Geo.power_growth n
  have := Geo.power_growth (2^n)
  unfold loglog logL at *
  omega

/-- Upper bounds only. No lower bound on the error expression is used. -/
def Sublinear (f : Nat → Rat) := ∀ c : Nat, Eventually fun d => (c:Rat)*f d ≤ d

namespace Sublinear
variable {f g : Nat → Rat}

theorem add (h : Sublinear f) (j : Sublinear g) : Sublinear fun d => f d + g d := by
  intro c
  apply ((h (2*c)).and (j (2*c))).map
  intro d e
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at e
  grind

theorem scale (h : Sublinear f) (a : Nat) : Sublinear fun d => (a:Rat)*f d := by
  intro c
  apply (h (c*a)).map
  intro d e
  rw [Rat.natCast_mul,Rat.mul_assoc] at e
  exact e

theorem constant (n : Nat) : Sublinear fun _ => (n:Rat) := by
  intro c
  refine ⟨c*n, fun d hd => ?_⟩
  dsimp only
  rwa [← Rat.natCast_mul,Rat.natCast_le_natCast]

theorem small (h : Sublinear f) {ε : Rat} (p : 0 < ε) :
    Eventually fun d => f d ≤ d*ε := by
  obtain ⟨c,_,pc,u⟩ := Log.huge ε 1 p 0
  apply (h c).map
  intro d e
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr pc)
  have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt u) (Rat.natCast_nonneg (a:=d))
  grind

theorem quotient {a : Nat → Nat} (large : ∀ n : Nat, Eventually fun d => n ≤ a d) :
    Sublinear fun d => (d:Rat)/a d := by
  intro c
  apply (large (c+1)).map
  intro d e
  have p := Rat.natCast_pos.mpr (show 0 < a d by omega)
  have u := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (show c ≤ a d by omega)) (Rat.natCast_nonneg (a:=d))
  apply Rat.le_of_mul_le_mul_right _ p
  rw [Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt p),Rat.mul_comm (d:Rat)]
  exact u

theorem overLog : Sublinear fun d => (d:Rat)/logL d :=
  quotient fun n => (grows n).map fun _ e => e.2.1

theorem overLoglog : Sublinear fun d => (d:Rat)/loglog d :=
  quotient fun n => (grows n).map fun _ e => e.2.2

theorem logarithm : Sublinear fun d => (logL d:Rat) := by
  intro c
  refine ⟨2^(2^(c+40)), fun d h => ?_⟩
  dsimp only
  rw [← Rat.natCast_mul,Rat.natCast_le_natCast]
  apply Nat.le_trans _ (polynomial c d h)
  apply Nat.mul_le_mul_left
  unfold logL
  exact Nat.le_trans (by omega : d.log2+2 ≤ d.log2+3)
    (by simpa only [Nat.pow_one] using
      Nat.pow_le_pow_right (show 1 ≤ d.log2+3 by omega) (show 1 ≤ 10 by decide))

theorem grid (B : Nat) : Sublinear fun d => ((largest B d:Rat)^2) := by
  intro c
  obtain ⟨D,h⟩ := margin 0 0 0 B c
  refine ⟨D+1, fun d hd => ?_⟩
  have e := h d (by omega)
  have a : 1 ≤ active d := Nat.pow_pos (by unfold logL; omega)
  have b : largest B d ≤ 2*active d*largest B d := by
    have := Nat.mul_le_mul_right (largest B d) a
    rw [Nat.mul_assoc]; omega
  have v := Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ_of_le b) 2) (vector_bound B d)
  dsimp only
  rw [← Rat.natCast_pow,← Rat.natCast_mul,Rat.natCast_le_natCast]
  have s : Cells.Scale.scale 0 0 0 d ≤ d.log2 := Nat.div_le_self ..
  have u := Nat.mul_le_mul (Nat.le_of_lt (Geo.power_growth c)) v
  rw [← Nat.pow_add] at u
  exact Nat.le_trans u (Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_trans e s))
    (Nat.log2_self_le (by omega)))

end Sublinear
end EH26.Param
