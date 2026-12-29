module

public import GeneralPosition.TreeDepth

@[expose] public section

namespace Cascade.Binary

def width (q t l : ℕ) := t/(2*q)+t/2^(q-l+2)
def need (q t l : ℕ) := t/(2*q)*l+t/2^(q-l+1)

variable {D t q l c : ℕ}

theorem need_le (t q : ℕ) : need q t q ≤ t := by
  unfold need
  rw [Nat.sub_self]
  have := Nat.div_mul_le_self t (2*q)
  rw [← mul_assoc,mul_comm _ 2,mul_assoc] at this
  omega

theorem width_one (q t : ℕ) : width q t 1 ≤ need q t 1 := by
  unfold width need
  rw [mul_one]
  apply Nat.add_le_add_left
  exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by positivity)

theorem need_add (h : l+1 ≤ q) (t : ℕ) :
    need q t l + width q t (l+1) ≤ need q t (l+1) := by
  unfold need width
  rw [show q-l+1=q-(l+1)+2 by omega,Nat.mul_succ]
  have hv : t/2^(q-(l+1)+2)*2 ≤ t/2^(q-(l+1)+1) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [mul_assoc,mul_comm 2,← pow_succ]
    exact Nat.div_mul_le_self _ _
  omega

theorem floor_half {a : ℕ} (ha : 0 < a) (h : a ≤ t) : t ≤ 2*a*(t/a) := by
  have ht := Nat.div_add_mod t a
  have hl := Nat.mod_lt t ha
  have hh : a ≤ a*(t/a) := Nat.le_mul_of_pos_right _ (Nat.div_pos h ha)
  rw [mul_assoc]
  omega

theorem weight_basic (hq : 8 ≤ q) (hc : 7 ≤ c) :
    64*c^2*weight q ≤ weight q^4*c^6 := by
  have hw : 200000 ≤ weight q := by
    unfold weight
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < q)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  rw [mul_right_comm,show (4:ℕ) = 3+1 by rfl,pow_succ]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (show 64 ≤ weight q^3 from
    le_trans (by decide : 64 ≤ 200000^3) (Nat.pow_le_pow_left hw _)))
    (Nat.pow_le_pow_right (by omega : 0 < c) (by decide : 2 ≤ 6))

theorem widths (hq : 8 ≤ q) (hc : 7 ≤ c)
    (hd : weight q^4*c^6 ≤ D) (ht : D ≤ 64*c^2*t) (l : ℕ) :
    D ≤ 256*q*c^2*width q t l ∧ t ≤ 2^(q-l+3)*width q t l := by
  have hw : weight q ≤ t := Nat.le_of_mul_le_mul_left
    (((weight_basic hq hc).trans hd).trans ht) (by positivity : 0 < 64*c^2)
  have hh : 2*q ≤ weight q := by
    unfold weight
    exact (Nat.mul_le_mul_right _ (by decide : 2 ≤ 200000)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have he : 2^(q-l+2) ≤ weight q := by
    unfold weight
    rw [pow_add,mul_comm _ ((2:ℕ)^2)]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  constructor
  · have hx := floor_half (by positivity) (hh.trans hw)
    apply ht.trans
    have hh' : t ≤ 2*(2*q)*width q t l :=
      hx.trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
    exact (Nat.mul_le_mul_left _ hh').trans_eq (by ring)
  have hx := floor_half (by positivity) (he.trans hw)
  rw [show q-l+3 = (q-l+2)+1 by omega,pow_succ,mul_comm _ 2]
  exact hx.trans (Nat.mul_le_mul_left _ (Nat.le_add_left ..))

end Cascade.Binary
