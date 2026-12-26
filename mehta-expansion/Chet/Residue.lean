module

public import Chet.Series
public import Mathlib.RingTheory.MvPowerSeries.Inverse

@[expose] public section

namespace Chet
noncomputable section
open PowerSeries Finset

variable {F G H A : Series} {d m : ℕ} {r : ℝ}

theorem Through.mul (h : Through d F G) (B : Series) : Through d (F*B) (G*B) := by
  intro k hk
  rw [convolution, convolution]
  exact sum_congr rfl fun j hj => by rw [h j (by simp at hj; omega)]

theorem through_mul_iff (hn : coeff 0 H ≠ 0) :
    Through d (F*H) (G*H) ↔ Through d F G := by
  refine ⟨fun h k hk => ?_, fun h => h.mul H⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have e := h k hk
    rw [convolution, convolution,sum_range_succ,sum_range_succ,Nat.sub_self] at e
    have l : (∑ j ∈ range k, coeff j F * coeff (k-j) H) =
        ∑ j ∈ range k, coeff j G * coeff (k-j) H :=
      sum_congr rfl fun j hj => by rw [ih j (mem_range.mp hj) (by simp at hj; omega)]
    rw [l] at e
    exact mul_right_cancel₀ hn (add_left_cancel e)

theorem D_mul (F G : Series) : D (F*G) = D F * G + F * D G := by
  ext k
  rw [coeff_D, map_add, convolution, convolution, convolution, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [coeff_D, coeff_D, Nat.cast_sub (by simp at hi; omega)]
  ring

theorem D_pow (H : Series) (t : ℕ) :
    D (H^(t+1)) = C ((t:ℝ)+1) * (H^t * D H) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ H (t+1), D_mul, ih, pow_succ]
    simp only [map_add,map_natCast,map_one,Nat.cast_add,Nat.cast_one]
    ring

theorem inv_eq (H : Series) (hr : coeff 0 H ≠ 0) : H * H⁻¹ = 1 :=
  MvPowerSeries.mul_inv_cancel H (show constantCoeff H ≠ 0 by
    rwa [← coeff_zero_eq_constantCoeff_apply])

/-- Residue computation without division of series. -/
theorem diagonal (h0 : coeff 0 A = 1) (hA : H*A = H-D H + A*X) (t : ℕ) :
    coeff t (H^t*A) = 1 := by
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    have e := coeff_D (H^(t+1)) (t+1)
    rw [D_pow,coeff_C_mul,Nat.cast_add,Nat.cast_one] at e
    have f := mul_left_cancel₀ (show (t:ℝ)+1 ≠ 0 by positivity) e
    rw [pow_succ,mul_assoc,hA,mul_add,mul_sub,← pow_succ,← mul_assoc (H^t) A,
      map_add,map_sub,f,shift,ih,sub_self,zero_add]

-- Normalized form of (1) after multiplying by r^m.
def Normal (m d : ℕ) (r : ℝ) (H : Series) : Prop :=
  Through d (C (m:ℝ) * H^m - D (H^m))
    (C (m:ℝ) * (C (r^m) * weight) * (1 - X * H⁻¹))

theorem normal_iff (hm : 0 < m) (hr : coeff 0 H ≠ 0)
    (hA : H*A = H-D H + A*X) :
    Normal m d r H ↔ Through d (H^m*A) (C (r^m)*weight) := by
  have inv : H * H⁻¹ = 1 := inv_eq H hr
  have h1 : coeff 0 (1-X*H⁻¹) ≠ 0 := by simp
  have e : C (m:ℝ) * H^m - D (H^m) = C (m:ℝ) * (H^m*A) * (1-X*H⁻¹) := by
    obtain _|t := m
    · omega
    rw [D_pow,pow_succ,Nat.cast_add,Nat.cast_one]
    have f : H*A*(1-X*H⁻¹) = H-D H := by
      rw [mul_sub,mul_one,show H*A*(X*H⁻¹) = H*H⁻¹*(A*X) by ring,inv,one_mul,hA]
      ring
    calc
      _ = C ((t:ℝ)+1)*H^t*(H-D H) := by ring
      _ = _ := by rw [← f]; ring
  unfold Normal
  rw [e,through_mul_iff h1]
  constructor <;> intro h k hk <;> specialize h k hk
  · rw [coeff_C_mul,coeff_C_mul] at h
    exact mul_left_cancel₀ (by positivity : (m:ℝ) ≠ 0) h
  · rw [coeff_C_mul,coeff_C_mul,h]

theorem residue (hm : 0 < m) (hr : coeff 0 H ≠ 0)
    (h0 : coeff 0 A = 1) (hA : H*A = H-D H + A*X)
    (low : Normal m (m-1) r H) :
    Normal m m r H ↔ r^m * ((m:ℝ)+1) = 1 := by
  rw [normal_iff hm hr hA] at low ⊢
  constructor
  · intro h
    have e := h m le_rfl
    rw [diagonal h0 hA,coeff_C_mul,weight,coeff_mk] at e
    exact e.symm
  · intro e k hk
    rcases hk.eq_or_lt with rfl | lt
    · rw [diagonal h0 hA,coeff_C_mul,weight,coeff_mk,e]
    · exact low k (by omega)

end
end Chet
