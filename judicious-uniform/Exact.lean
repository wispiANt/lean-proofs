module

public import FreeBand

@[expose] public section

/-! Positive-denominator fractions for checking price rectangles by kernel
reduction. Arithmetic on the two naturals avoids normalizing gcds. -/
namespace TwoColours.Reduced
structure Fr where
  num : ℕ
  den : ℕ
  pos : 0 < den

namespace Fr
def nat (n : ℕ) : Fr := ⟨n,1,by decide⟩
def add (a b : Fr) : Fr := ⟨Nat.add (Nat.mul a.num b.den) (Nat.mul b.num a.den),Nat.mul a.den b.den,Nat.mul_pos a.pos b.pos⟩
def sub (a b : Fr) : Fr := ⟨Nat.sub (Nat.mul a.num b.den) (Nat.mul b.num a.den),Nat.mul a.den b.den,Nat.mul_pos a.pos b.pos⟩
def mul (a b : Fr) : Fr := ⟨Nat.mul a.num b.num,Nat.mul a.den b.den,Nat.mul_pos a.pos b.pos⟩
def pow (a : Fr) (n : ℕ) : Fr := ⟨Nat.pow a.num n,Nat.pow a.den n,Nat.pow_pos a.pos⟩
def inv (a : Fr) : Fr := if h : 0 < a.num then ⟨a.den,a.num,h⟩ else nat 0
def div (a b : Fr) := a.mul b.inv
def le (a b : Fr) : Bool := Nat.ble (Nat.mul a.num b.den) (Nat.mul b.num a.den)
def hi (a b : Fr) := if a.le b then b else a
def lo (a b : Fr) := if a.le b then a else b

noncomputable def val (a : Fr) : ℝ := a.num / (a.den : ℝ)

variable (a b : Fr) (n : ℕ)
lemma nadd (x y : ℕ) : Nat.add x y = x+y := rfl
lemma nmul (x y : ℕ) : Nat.mul x y = x*y := rfl
lemma nsub (x y : ℕ) : Nat.sub x y = x-y := rfl
lemma npow (x y : ℕ) : Nat.pow x y = x^y := rfl
lemma le_iff : a.le b = true ↔ a.num*b.den ≤ b.num*a.den := Iff.of_eq Nat.ble_eq
lemma den_pos : 0 < (a.den:ℝ) := by exact_mod_cast a.pos
lemma nn : 0 ≤ a.val := by unfold val; positivity
@[simp] lemma vnat : (nat n).val = n := by simp [val,nat]
@[simp] lemma vadd : (a.add b).val = a.val + b.val := by
  have ha := a.den_pos
  have hb := b.den_pos
  simp only [val,add,nadd,nmul,Nat.cast_mul,Nat.cast_add]
  field_simp
@[simp] lemma vmul : (a.mul b).val = a.val * b.val := by
  simp only [val,mul,nmul,Nat.cast_mul,mul_div_mul_comm]
@[simp] lemma vpow : (a.pow n).val = a.val ^ n := by simp [val,pow,div_pow]
@[simp] lemma vinv : a.inv.val = a.val⁻¹ := by
  unfold inv
  split
  · simp [val]
  next h =>
    have ha := Nat.eq_zero_of_not_pos h
    simp [val,nat,ha]
@[simp] lemma vdiv : (a.div b).val = a.val / b.val := by simp [div,div_eq_mul_inv]
@[simp] lemma vle : a.le b = true ↔ a.val ≤ b.val := by
  rw [le_iff]
  simp only [val,div_le_div_iff₀ a.den_pos b.den_pos]
  norm_cast
@[simp] lemma vhi : (a.hi b).val = max a.val b.val := by simp [hi,apply_ite val,max_def]
@[simp] lemma vlo : (a.lo b).val = min a.val b.val := by simp [lo,apply_ite val,min_def]
@[simp] lemma vsub : (a.sub b).val = max 0 (a.val-b.val) := by
  have ha := a.den_pos
  have hb := b.den_pos
  unfold sub
  by_cases h : a.val ≤ b.val
  · rw [max_eq_left (sub_nonpos.mpr h)]
    have hu : a.num*b.den ≤ b.num*a.den := (le_iff _ _).mp ((a.vle b).mpr h)
    simp [val,Nat.sub_eq_zero_of_le hu]
  rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
  have hu : b.num*a.den ≤ a.num*b.den := (le_iff _ _).mp ((b.vle a).mpr (le_of_not_ge h))
  simp only [val,nsub,nmul,Nat.cast_sub hu,Nat.cast_mul]
  field_simp

/-- Geometric sum at a nonnegative base. -/
def geom (a : Fr) (n : ℕ) : Fr :=
  if a.le (nat 1) then
    if (nat 1).le a then nat n else ((nat 1).sub (a.pow n)).div ((nat 1).sub a)
  else ((a.pow n).sub (nat 1)).div (a.sub (nat 1))

lemma vgeom : (a.geom n).val = sec n a.val := by
  rw [sec_closed,max_eq_right a.nn]
  unfold geom
  simp only [vle,vnat,Nat.cast_one]
  split
  next h =>
    split
    next h' => simp [le_antisymm h h']
    next h' =>
      rw [ite_eq_right (by exact ne_of_lt (lt_of_not_ge h'))]
      simp only [vdiv,vsub,vnat,Nat.cast_one,vpow,
        max_eq_right (sub_nonneg.mpr (pow_le_one₀ a.nn h)),max_eq_right (sub_nonneg.mpr h)]
      rw [← neg_div_neg_eq,neg_sub,neg_sub]
  next h =>
    have ha := lt_of_not_ge h
    rw [ite_eq_right (ne_of_gt ha)]
    simp only [vdiv,vsub,vnat,Nat.cast_one,vpow,
      max_eq_right (sub_nonneg.mpr (one_le_pow₀ ha.le)),max_eq_right (sub_nonneg.mpr ha.le)]

def ratio (n : ℕ) (r s t : Fr) :=
  (((nat 1).sub (r.mul t)).geom n).div (((nat 1).add (r.mul s)).geom n)

lemma vratio (r s t : Fr) :
    (ratio n r s t).val = rel n r.val s.val t.val := by
  simp only [ratio,vdiv,vgeom,vsub,vmul,vnat,Nat.cast_one,vadd,rel,sec,max_eq_right (le_max_left _ _)]

end Fr
end TwoColours.Reduced
