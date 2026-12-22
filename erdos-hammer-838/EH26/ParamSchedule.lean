module

public import EH26.ParamLimits

/-! Choices for ordinary observations. The dyadic grid agrees with
Cells.Grid.largest, so its order-vector estimates apply unchanged. -/

@[expose] public section
namespace EH26.Param
open EH25.Geo Cells.Grid

theorem lpos (d : Nat) : 0 < (logL d:Rat) := Rat.natCast_pos.mpr (by unfold logL; omega)
theorem vpos (d : Nat) : 0 < (loglog d:Rat) := Rat.natCast_pos.mpr (by unfold loglog; omega)

theorem quotient_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a/b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

def heavy (B d : Nat) : Rat := 1/(largest B d:Rat)^2
def slope (d : Nat) : Rat := 4/(logL d:Rat)^2
def density (d : Nat) : Rat := 1/(logL d:Rat)^4
def factor (d : Nat) : Rat := (logL d:Rat)^4/16
def cutoff (d : Nat) := d*(logL d)^7
def letter (q : Nat) := 2*(((q+1)*(16*(q+1))+1).log2+1)
def sparse (B q d : Nat) := 4*slope d*((q:Rat)*B)
def dense (d : Nat) := 4*(d:Rat)/density d
def rounds (B q d : Nat) := 1/heavy B d + sparse B q d + dense d
def trunc (B q d : Nat) := rounds B q d/cutoff d
def gain (B C q d : Nat) := 1/heavy B d + sparse B q d * letter q +
  (C:Rat)*d/(loglog d:Rat)^2 + (C:Rat)*logL d + (d:Rat)*trunc B q d

theorem cutoff_pos {d : Nat} (h : 0 < d) : 0 < cutoff d :=
  Nat.mul_pos h (Nat.pow_pos (by unfold logL; omega))

theorem heavy_bounds (B d : Nat) : 0 < heavy B d ∧ heavy B d ≤ 1/4 ∧
    2*(largest B d:Rat)*heavy B d ≤ 1 := by
  have h : 2 ≤ largest B d := Nat.pow_le_pow_right (n:=2) (by decide)
    (show 1 ≤ gridBits B d by unfold gridBits loglog; omega)
  have u := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_ofNat] at u
  have p := Rat.natCast_pos.mpr (show 0 < largest B d by omega)
  have v := Rat.pow_pos (n:=2) p
  have e : heavy B d*(largest B d:Rat)^2 = 1 := Rat.div_mul_cancel (Rat.ne_of_gt v)
  have w := Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt p)
  have b := pow_mono (by decide : (0:Rat) ≤ 2) u 2
  simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at e b v
  refine ⟨quotient_pos (by decide) (Rat.pow_pos p),?_,?_⟩
  · apply Rat.le_of_mul_le_mul_right _ v
    have := Rat.mul_le_mul_of_nonneg_left b (show (0:Rat) ≤ 1/4 by decide +kernel)
    grind
  · have := Rat.mul_le_mul_of_nonneg_right w (Rat.le_of_lt (show 0 < heavy B d from
      quotient_pos (by decide) (Rat.pow_pos p)))
    grind

theorem heavy_count (B d : Nat) : 1/heavy B d = (largest B d:Rat)^2 := by
  have h : heavy B d * (largest B d:Rat)^2 = 1 :=
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (Rat.natCast_pos.mpr
      (show 0 < largest B d from Nat.pow_pos (by decide)))))
  calc
    _ = 1/heavy B d * (heavy B d * (largest B d:Rat)^2) := by rw [h,Rat.mul_one]
    _ = _ := by rw [← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt (heavy_bounds B d).1),
      Rat.one_mul]

theorem slope_pos (d : Nat) : 0 < slope d :=
  quotient_pos (by decide) (Rat.pow_pos (lpos d))

theorem density_pos (d : Nat) : 0 < density d :=
  quotient_pos (by decide) (Rat.pow_pos (lpos d))

theorem slope_pay (d : Nat) : slope d * (logL d:Rat)^2 = 4 :=
  Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (lpos d)))

theorem density_pay (d : Nat) : density d * (logL d:Rat)^4 = 1 :=
  Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (lpos d)))

theorem admissible (d : Nat) :
    0 ≤ slope d ∧ 0 ≤ factor d ∧ 0 ≤ density d ∧
    1 ≤ factor d*(slope d*slope d) ∧ factor d*density d ≤ 1/8 := by
  have e := slope_pay d
  have a : factor d * 16 = (logL d:Rat)^4 := Rat.div_mul_cancel (by decide)
  have b := density_pay d
  have i := congrArg (fun x : Rat => x*x) e
  have j := congrArg (fun x : Rat => x*(slope d*slope d)) a
  have u := congrArg (fun x : Rat => x*density d) a
  simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at i j u b
  refine ⟨Rat.le_of_lt (slope_pos d),div_nn (Rat.pow_nonneg Rat.natCast_nonneg)
    (by decide),Rat.le_of_lt (density_pos d),?_,?_⟩ <;> grind

theorem dense_count (d : Nat) : dense d = 4*(d:Rat)*(logL d:Rat)^4 := by
  have u : dense d * density d = 4*(d:Rat) :=
    Rat.div_mul_cancel (Rat.ne_of_gt (density_pos d))
  have h := density_pay d
  calc
    dense d = dense d*(density d*(logL d:Rat)^4) := by rw [h,Rat.mul_one]
    _ = _ := by rw [← Rat.mul_assoc,u]

end EH26.Param
