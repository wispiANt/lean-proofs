module

public import Chet.Residue

@[expose] public section

namespace Chet
noncomputable section
open PowerSeries Finset

variable {F G H A S : Series} {d m : ℕ} {r a : ℝ}

theorem Through.trans (h : Through d F G) (j : Through d G H) : Through d F H :=
  fun k hk => (h k hk).trans (j k hk)

theorem Through.symm (h : Through d F G) : Through d G F :=
  fun k hk => (h k hk).symm

theorem Through.pow (h : Through d F G) (n : ℕ) : Through d (F^n) (G^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact fun _ _ => rfl
  | succ n ih =>
    rw [pow_succ,pow_succ]
    apply (ih.mul F).trans
    rw [mul_comm (G^n),mul_comm (G^n)]
    exact h.mul _

theorem coeff0_mul (F G : Series) : coeff 0 (F*G) = coeff 0 F * coeff 0 G := by
  simp only [coeff_zero_eq_constantCoeff_apply, map_mul]

theorem coeff0_pow (F : Series) (n : ℕ) : coeff 0 (F^n) = (coeff 0 F)^n := by
  simp only [coeff_zero_eq_constantCoeff_apply, map_pow]

theorem root_const (hm : 0 < m) (s0 : coeff 0 S = 1) (g0 : coeff 0 G = 1)
    (h : RootEq m d S G) : Through d (G^m*S) 1 := by
  have v : Through d (D (G^m*S)) 0 := by
    unfold RootEq at h
    obtain _|t := m
    · omega
    have b := h.mul (G^t)
    rw [zero_mul] at b
    rw [D_mul,D_pow,pow_succ]
    convert b using 1
    push_cast
    ring
  intro k hk
  cases k with
  | zero => rw [coeff0_mul,coeff0_pow,s0,g0,one_pow,one_mul,coeff_zero_one]
  | succ k =>
    have b := v (k+1) hk
    rw [coeff_D,map_zero] at b
    rw [coeff_one,ite_eq_right (by omega)]
    exact (mul_eq_zero.mp b).resolve_left (by positivity)

theorem root_power (hm : 0 < m) (s0 : coeff 0 S = 1) (g0 : coeff 0 G = 1)
    (h : RootEq m d S G) (hg : Through d (H*G) (C r)) :
    Through d (H^m) (C (r^m) * S) := by
  have e := (root_const hm s0 g0 h).mul (H^m)
  rw [one_mul, mul_comm _ (H^m), ← mul_assoc, ← mul_pow] at e
  rw [map_pow]
  exact e.symm.trans ((hg.pow m).mul S)

theorem aux_exists (hr : coeff 0 H ≠ 0) :
    ∃ A : Series, coeff 0 A = 1 ∧ H*A = H-D H + A*X := by
  let A := (H-X)⁻¹ * (H-D H)
  have e : (H-X)*A = H-D H := by
    unfold A
    rw [← mul_assoc,inv_eq _ (by rw [map_sub,coeff_zero_X,sub_zero]; exact hr),one_mul]
  refine ⟨A,?_,?_⟩
  · have f := congrArg (coeff 0) e
    rw [coeff0_mul,map_sub,coeff_zero_X,sub_zero,map_sub,coeff_D,Nat.cast_zero,zero_mul,
      sub_zero] at f
    exact mul_left_cancel₀ hr (f.trans (mul_one _).symm)
  · rw [sub_mul,mul_comm X] at e
    exact sub_eq_iff_eq_add.mp e

theorem exists_H (hm : 0 < m) (g0 : coeff 0 G = 1) (r : ℝ) :
    ∃ H : Series, coeff 0 H = r ∧ coeff m H = 0 ∧ Through (m-1) (H*G) (C r) := by
  let B := C r * G⁻¹
  have e : B*G = C r := by
    unfold B
    rw [mul_assoc,mul_comm G⁻¹,inv_eq G (by simp [g0]),mul_one]
  let H := PowerSeries.mk fun i => if i < m then coeff i B else 0
  have h : Through (m-1) H B := by
    intro i hi
    unfold H; rw [coeff_mk, ite_eq_left (by omega)]
  refine ⟨H,?_,?_,?_⟩
  · have f := congrArg (coeff 0) e
    rw [coeff0_mul,g0,mul_one,coeff_zero_C] at f
    exact (h 0 (by omega)).trans f
  · simp [H]
  · simpa only [e] using h.mul G


theorem inverse_low (hr : coeff 0 H ≠ 0) (ra : r*a = 1)
    (hg : Through d (H*G) (C r)) :
    Through d H⁻¹ (C a * G) := by
  apply (through_mul_iff hr).mp
  rw [mul_comm H⁻¹,inv_eq H hr]
  have e := hg.mul (C a)
  rw [← map_mul,ra,map_one] at e
  rw [show C a * G * H = H * G * C a by ring]
  exact e.symm

theorem normal_iff_identity (hr : coeff 0 H ≠ 0) (rr : r ≠ 0) (ra : r*a = 1)
    (hg : Through (m-1) (H*G) (C r)) (hp : Through (m-1) (H^m) (C (r^m)*S))
    (hd : d ≤ m) : Normal m d r H ↔ Identity m d a S G := by
  have v := (inverse_low hr ra hg).mul weight
  have eq : Through d (H⁻¹*weight*X) (C a*G*weight*X) := by
    rintro (_|k) hk
    · rw [coeff_zero_mul_X,coeff_zero_mul_X]
    rw [shift,shift,v k (by omega)]
  have rhs : C (m:ℝ) * (C (r^m) * weight) * (1 - X * H⁻¹) =
      C (r^m) * (C (m:ℝ) * (weight - H⁻¹*weight*X)) := by ring
  unfold Normal Identity Through
  rw [rhs]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  have lhs : coeff k (C (m:ℝ) * H^m - D (H^m)) =
      r^m * coeff k (C (m:ℝ) * S - D S) := by
    rw [map_sub,coeff_C_mul,coeff_D,map_sub,coeff_C_mul,coeff_D]
    by_cases h : k = m
    · rw [h]; ring
    rw [hp k (by omega),coeff_C_mul]
    ring
  have rhs' : coeff k (C (m:ℝ)*(weight-H⁻¹*weight*X)) =
      coeff k (C (m:ℝ)*(weight-C a*(G*weight*X))) := by
    rw [coeff_C_mul, coeff_C_mul, map_sub, map_sub, eq k hk]
    simp only [mul_assoc]
  rw [lhs, coeff_C_mul, rhs']
  exact ⟨mul_left_cancel₀ (pow_ne_zero _ rr), congrArg (fun x : ℝ => r^m * x)⟩

end
end Chet
