module

public import Chord.CompactRationalCenters
public import Chord.PackedTightSign
public import Mathlib.Algebra.Order.Round

@[expose] public section

/-! The five inputs to a compact Taylor certificate. Both signs and both
deficit endpoints use the same moments. The centre series is independent
of the degree used on the rectangle. Its remainder check needs no moments. -/

open Set Chord.Packing Chord.Packing.PackedRationalRectangle

namespace Chord.AnalyticKernel

structure Tile where
  a₀ : ℚ
  a₁ : ℚ
  m₀ : ℚ
  m₁ : ℚ
  degree : ℕ

namespace Tile

def scale : ℚ := 1125899906842624
def ε : ℚ := 1 / scale
def nearest (x : ℚ) : ℚ := (round (x * scale) : ℚ) / scale
def upward (x : ℚ) : ℚ := (⌈x * scale⌉ : ℚ) / scale

theorem le_upward (x : ℚ) : x ≤ upward x :=
  (le_div_iff₀ (by decide +kernel : 0 < scale)).mpr (Int.le_ceil _)

private theorem round_bound (x : ℚ) : |x - nearest x| ≤ ε / 2 := by
  have hs : 0 < scale := by decide +kernel
  unfold nearest ε
  have eq : x - (round (x * scale) : ℚ) / scale = (x*scale - round (x*scale))/scale := by
    rw [sub_div,mul_div_cancel_right₀ _ hs.ne']
  rw [eq,abs_div,abs_of_pos hs,div_right_comm]
  exact div_le_div_of_nonneg_right (abs_sub_round _) hs.le

def order (z : ℚ) : ℕ := 20 + 4 * ⌈z⌉₊

def accurate (z : ℚ) : Prop :=
  z^(order z+1) / ((order z+1).factorial : ℚ) ≤ ε / 2

instance (z : ℚ) : Decidable (accurate z) := by unfold accurate; infer_instance

def expCoeff (z : ℚ) := nearest (rationalExpCenter (order z) z)
def coeff (z : ℚ) (j : ℕ) := nearest (rationalMomentCenter j (order z) z)

theorem exp_bound {z : ℚ} (h : accurate z) :
    z^(order z+1) / ((order z+1).factorial : ℚ) +
      |rationalExpCenter (order z) z - expCoeff z| ≤ ε :=
  (add_le_add h (round_bound _)).trans_eq (add_halves _)

theorem moment_bound {z : ℚ} (hz : 0 ≤ z) (h : accurate z) (j : ℕ) :
    z^(order z+1) / (((order z+1).factorial : ℚ) * (j+order z+2 : ℕ)) +
      |rationalMomentCenter j (order z) z - coeff z j| ≤ ε := by
  rw [← div_div]
  have hone : (1 : ℚ) ≤ (j+order z+2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ j+order z+2)
  exact (add_le_add ((div_le_self (by positivity) hone).trans h)
    (round_bound _)).trans_eq (add_halves _)

def expError (r : ℚ) (d n : ℕ) := upward
  ((3/8)^n * (r^(d+1) / ((d+1).factorial : ℚ)) +
    ε * (∑ j ∈ Finset.range (d+1), r^j/(j.factorial : ℚ)))

def momentError (r : ℚ) (d k : ℕ) := upward
  (r^(d+1) / (((d+1).factorial : ℚ) * (k+d+2 : ℕ)) +
    ∑ j ∈ Finset.range (d+1), (r^j/(j.factorial : ℚ))*ε)

def box (t : Tile) (high : Bool) : CompactLowerEBox where
  a₀ := t.a₀
  a₁ := t.a₁
  m₀ := t.m₀
  m₁ := t.m₁
  highDeficit := high
  degree := t.degree
  valueExp := expCoeff ((t.a₀+t.a₁)/2)
  valueMoment := coeff ((t.a₀*t.m₀+t.a₁*t.m₁)/2)
  errorExp := expError ((t.a₁-t.a₀)/2) t.degree 0
  errorMoment := momentError ((t.a₁*t.m₁-t.a₀*t.m₀)/2) t.degree 0

def ready (t : Tile) := decide (0 ≤ t.a₀ ∧ t.a₀ < t.a₁ ∧ 0 ≤ t.m₀ ∧ t.m₀ < t.m₁ ∧
    t.m₁ ≤ 1 ∧ accurate (t.box false).centerExp ∧ accurate (t.box false).centerMoment)

def valid (t : Tile) (ht : t.ready = true) (high : Bool) : (t.box high).Valid := by
  obtain ⟨ha,hA,hm,hM,_,he,hψ⟩ := of_decide_eq_true ht
  let b := t.box high
  have hz : 0 ≤ b.centerMoment := div_nonneg (add_nonneg (mul_nonneg ha hm)
    (mul_nonneg (ha.trans hA.le) (hm.trans hM.le))) (by norm_num)
  refine ⟨ha,hA,hm,hM,ε,fun _ => ε,?_,?_,?_,?_⟩
  · exact exp_center_error_of_rational (order b.centerExp)
      (div_nonneg (add_nonneg ha (ha.trans hA.le)) (by norm_num)) (exp_bound he)
  · intro j _
    exact moment_center_error_of_rational j (order b.centerMoment) hz (moment_bound hz hψ j)
  · have h := le_upward (b.radiusExp^(b.degree+1)/((b.degree+1).factorial : ℚ)+
      ε*(∑ j ∈ Finset.range (b.degree+1), b.radiusExp^j/(j.factorial : ℚ)))
    have hh : _ ≤ b.errorExp := h.trans_eq (by simp [b,box,expError,CompactLowerEBox.radiusExp])
    simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,
      Rat.cast_sum] using (Rat.cast_le (K := ℝ)).mpr hh
  · have h := le_upward (b.radiusMoment^(b.degree+1)/
        (((b.degree+1).factorial : ℚ)*(0+b.degree+2 : ℕ))+
      ∑ j ∈ Finset.range (b.degree+1), (b.radiusMoment^j/(j.factorial : ℚ))*ε)
    simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,
      Rat.cast_sum] using (Rat.cast_le (K := ℝ)).mpr (show _ ≤ b.errorMoment from h)

def sign (p : PackedRationalRectangle) : Bool :=
  let b := p.polynomial.absSum.log2+1
  let xy : Fin 2 → ℤ := ![2^(b+1),2^((b+1)*(p.polynomial.degree 0+1))]
  let N := p.polynomial.evaluate (RingHom.id ℤ) xy
  decide (0 ≤ N ∧ N.toNat &&& geometricDigitMask b
    ((p.polynomial.degree 0+1)*(p.polynomial.degree 1+1)) = 0)

theorem sign_sound {p : PackedRationalRectangle} (h : sign p = true) :
    PackedSign p (p.polynomial.plainBound.log2+1) :=
  PackedSign.of_absSum_log2 (of_decide_eq_true h)

end Tile
end Chord.AnalyticKernel
