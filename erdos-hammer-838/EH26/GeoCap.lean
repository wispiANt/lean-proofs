module

public import EH25.OptBits
public import EH26.GeoMin

/-! The upper cap for the concrete tests follows from steep doubling. -/

@[expose] public section
namespace EH26.Geo
open EH25.Opt.Log

theorem log_large {n d : Nat} (h : 2^d ≤ n) : d ≤ n.log2 := by
  simpa only [Nat.log2_two_pow] using log_mono h

theorem log_pos {n : Nat} (hn : 2 ≤ n) : 0 < (n.log2 : Rat) :=
  Rat.natCast_pos.mpr (log_large (d:=1) hn)

/-- Dividing an additive error C d by d², uniformly above a power of two. -/
theorem slack {e C : Rat} (he : 0 < e) :
    ∃ N : Nat, 2 ≤ N ∧ ∀ n ≥ N, C * (n.log2 : Rat) ≤ e * (n.log2 : Rat)^2 := by
  obtain ⟨d,_,hd,h⟩ := huge e C he 1
  have le : 2 ≤ 2^d := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ d from hd)
  refine ⟨2^d,le,?_⟩
  intro n hn
  have a := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (log_large hn))
    (Rat.le_of_lt he)
  have b := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (Rat.le_of_lt h) a)
    (Rat.natCast_nonneg (a:=n.log2))
  rw [Rat.pow_succ,Rat.pow_one]
  grind

theorem div_upper {x y z : Rat} (hy : 0 < y) (h : x ≤ z*y) : x/y ≤ z :=
  Rat.not_lt.mp (fun lt => (Rat.not_lt.mpr h) ((Rat.lt_div_iff hy).mp lt))

theorem scale_cap {e : Rat} (he : 0 < e) :
    ∃ N : Nat, ∀ n ≥ N, scale n ≤ 1 + e := by
  obtain ⟨N,hN,h⟩ := slack (C:=9) he
  refine ⟨N,?_⟩
  intro n hn
  have hn' := Nat.le_trans hN hn
  apply div_upper (Rat.pow_pos (n:=2) (log_pos hn'))
  have a := Rat.natCast_le_natCast.mpr (log_bound n hn')
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat] at a
  specialize h n hn
  grind

theorem capBound (z : Rat) (hz : tests.belowSup z) : z ≤ 1 := by
  obtain ⟨w,zw,h⟩ := hz
  apply Classical.byContradiction
  intro hn
  obtain ⟨N,u⟩ := scale_cap (e:=z-1) (by grind)
  obtain ⟨n,hn,hb⟩ := h N
  specialize u n hn
  grind

end EH26.Geo
