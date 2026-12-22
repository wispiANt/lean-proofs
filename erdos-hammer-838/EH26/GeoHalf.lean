module

public import EH26.GeoBlock

/-! The asymptotic upper bound 1/2 by growing the Pascal blocks. -/

@[expose] public section
namespace EH26.Geo
open EH25.Opt.Log

theorem quadratic_cap {m h C : Nat} (pos : 0 < h)
    (bound : ∀ d : Nat, 2*h*(g (2^d)).log2 ≤ m*d^2 + C*d)
    (z : Rat) (hz : tests.belowSup z) : 2*(h : Rat)*z ≤ m := by
  obtain ⟨w,zw,cof⟩ := (dyadic_below z).mp hz
  have ph := Rat.natCast_pos.mpr pos
  have h2 := Rat.mul_pos (show (0 : Rat) < 2 by decide) ph
  apply Classical.byContradiction
  intro contra
  have e : 0 < 2*(h : Rat)*w - m := by
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt zw) (Rat.le_of_lt h2)
    grind
  obtain ⟨D,_,hD,gt⟩ := huge _ (C:Rat) e 0
  obtain ⟨d,hd,low⟩ := cof D
  have pd := Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le hD hd)
  have high := Rat.natCast_le_natCast.mpr (bound d)
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat] at high
  simp only [scale,Nat.log2_two_pow] at low
  have lo := Rat.mul_le_mul_of_nonneg_right low (Rat.pow_nonneg (n:=2) (Rat.le_of_lt pd))
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos pd))] at lo
  have cmp := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left lo (Rat.le_of_lt h2)) high
  have grow := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hd) (Rat.le_of_lt e)
  have strict := Rat.mul_pos pd
    (show 0 < (d : Rat) * (2*h*w - m) - C by grind)
  rw [Rat.pow_succ,Rat.pow_one] at cmp
  grind

theorem halfBound (z : Rat) (hz : tests.belowSup z) : z ≤ 1/2 := by
  apply Classical.byContradiction
  intro no
  have e : 0 < 2*z - 1 := by
    have a := (Rat.div_lt_iff (show (0 : Rat) < 2 by decide)).mp (Rat.not_le.mp no)
    grind
  obtain ⟨t,ht,p,w⟩ := huge _ 1 e 5
  have v := quadratic_cap (h:=(t+1)*t) (m:=(t+1)*(t+1)) (C:=Pascal.constant _ _)
    (Nat.mul_pos (Nat.succ_pos _) p) (Pascal.iterate _ _ (Pascal.parameters t ht)
    (Nat.mul_pos (Nat.succ_pos _) p)) z hz
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at v
  have q := Rat.natCast_pos.mpr p
  have strict := Rat.mul_pos (show 0 < (t:Rat)+1 by grind)
    (show 0 < (t : Rat)*(2*z-1) - 1 by grind)
  grind

end EH26.Geo
