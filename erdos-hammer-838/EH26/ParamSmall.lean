module

public import EH26.ParamChoice
public import EH26.ParamNoise

/-! Powers of all mesh sizes and of the padded polylogarithmic
factors fit with any fixed polynomial saving. -/

@[expose] public section
namespace EH26.Param
open Cells.Grid

theorem polylog (a : Nat) : Eventually fun d => a*(loglog d)^10 ≤ d.log2 := by
  refine ⟨2^(2^(2^(a+40))),fun d hd => ?_⟩
  have p := Geo.log_large hd
  have big : 2 ≤ d.log2 := Nat.le_trans (show 2^1 ≤ 2^(2^(a+40)) from
    Nat.pow_le_pow_right (by decide) (Nat.pow_pos (by decide))) p
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (loglog_le d big) _))
    (polynomial a _ p)

theorem grid_log (B d : Nat) : gridBits B d ≤ coefficient B*(loglog d)^10 := by
  have p : 1 ≤ active d := Nat.pow_pos (by unfold logL; omega)
  have l : largest B d ≤ 2*active d*largest B d + 1 := by
    have := Nat.mul_le_mul_right (largest B d) p
    rw [Nat.mul_assoc]; omega
  have z := Nat.le_trans l (Nat.le_trans (Nat.le_mul_of_pos_right _
    (show 0 < 2*active d*largest B d + 1 from Nat.succ_pos _))
    (by rw [← Nat.pow_two]; exact vector_bound B d))
  have t := Geo.log_mono z
  rwa [largest,Nat.log2_two_pow,Nat.log2_two_pow] at t

theorem subpower (B a n r : Nat) :
    Eventually fun d => a*(logL d)^n*(largest B d)^r ≤ d := by
  apply ((polylog (a+n+r*coefficient B)).and (grows 1)).map
  intro d t
  have u := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_lt (Geo.power_growth a))
    (Nat.pow_le_pow_left (u_bound d) n)) (Nat.le_refl ((largest B d)^r))
  apply Nat.le_trans u
  rw [largest,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add]
  apply Nat.le_trans _ (Nat.log2_self_le (Nat.ne_of_gt t.2.1))
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_trans _ t.1
  have p : 1 ≤ loglog d := by unfold loglog; omega
  have s : loglog d ≤ (loglog d)^10 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right p (show 1 ≤ 10 by decide)
  have a₀ := Nat.mul_le_mul_left a (Nat.le_trans p s)
  have b := Nat.mul_le_mul_right n s
  have c := Nat.mul_le_mul_right r (grid_log B d)
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc r,Nat.mul_comm r,Nat.mul_comm n]
  rw [Nat.mul_one] at a₀
  exact Nat.add_le_add (Nat.add_le_add a₀ b) c

def sampleSize (d : Nat) := (logL d)^2

theorem enough_bands (k : Nat) : Eventually fun d =>
    ∀ S : Band.Source k d, 0 < sampleSize d ∧ sampleSize d ≤ S.F.q := by
  apply (subpower 0 (inverseScale k) 2 0).map
  intro d t S
  rw [Nat.pow_zero,Nat.mul_one,Nat.mul_comm] at t
  have p : 0 < EH25.Opt.mBase k := by unfold EH25.Opt.mBase; omega
  exact ⟨Nat.pow_pos (by unfold logL; omega),
    Nat.le_of_mul_le_mul_right (Nat.le_trans t (source_bounds S).1)
      (Nat.mul_pos (Nat.mul_pos (by decide) p) p)⟩

theorem padded (C : Nat) : Eventually fun d => C*cutoff d ≤ d^2 := by
  apply (subpower 0 C 7 0).map
  intro d t
  rw [Nat.pow_zero,Nat.mul_one] at t
  rw [cutoff,Nat.pow_two]
  have := Nat.mul_le_mul_left d t
  grind

end EH26.Param
