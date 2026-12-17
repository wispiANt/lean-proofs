module

public import Chet.LargeDefs
public import Chet.Residue

@[expose] public section

open Finset PowerSeries
namespace Chet.Large
noncomputable section

private def geom : Series := PowerSeries.mk fun _ => 1
private theorem geom_eq : geom * (1-X) = 1 := by
  ext k
  rw [mul_sub, mul_one, map_sub, coeff_one]
  cases k with
  | zero => simp [geom]
  | succ k => rw [shift]; simp [geom]

variable {m : ℕ} {h a : ℝ} {U w g : ℕ → ℝ} {S : Series}

private theorem differentiated (e : S * (1-X) = 1-PowerSeries.mk U) :
    D S * (1-X) = S*X - D (PowerSeries.mk U) := by
  have dx (F : Series) : D (1-F) = -D F := by
    ext k
    rw [coeff_D, map_sub, coeff_one, map_neg, coeff_D]
    cases k <;> simp
  have xx : D (X : Series) = X := by
    ext k
    rw [coeff_D, coeff_X]
    split <;> simp_all
  have t := congrArg D e
  rw [D_mul, dx, xx, dx] at t
  rw [sub_eq_add_neg (S*X),← t]
  ring

private theorem bridge_identity (_hm : 0 < m) (mh : (m:ℝ)*h=1)
    (u0 : U 0=0) (g0 : g 0=1) (ha : a=1+h*(1+((m:ℝ)-1)*U 1))
    (last : ∀ i : ℕ, 0 < i → i < m →
      (1-i*h+h)*U i + a*g i = (1-i*h-h)*U (i+1))
    (e : S * (1-X) = 1-PowerSeries.mk U) :
    Identity m m a S (PowerSeries.mk g) := by
  apply (through_mul_iff (H:=(1-X)^2) (by simp)).mp
  rw [show (C (m:ℝ)*S-D S)*(1-X)^2 =
      (C (m:ℝ)*(1-PowerSeries.mk U)+D (PowerSeries.mk U))*(1-X)
        -(1-PowerSeries.mk U)*X by
        have de := differentiated e
        rw [sq, ← mul_assoc, sub_mul, mul_assoc, e, de, ← e]
        ring]
  rw [show (C (m:ℝ)*(weight-C a*(PowerSeries.mk g*weight*X)))*(1-X)^2 =
        C (m:ℝ)*(1-C a*(PowerSeries.mk g*X)) by
      calc
        _ = C (m:ℝ)*(1-C a*(PowerSeries.mk g*X))*((1-X)^2*weight) := by ring
        _ = _ := by rw [weight_identity,mul_one]]
  rw [mul_sub, mul_one]
  rintro (_|i) hi
  · rw [map_sub,map_sub,map_add,coeff_D]; simp [u0]
  rw [map_sub,map_sub,shift,shift,map_add,map_add,coeff_C_mul,coeff_C_mul,
    coeff_D,coeff_D,coeff_C_mul,map_sub,map_sub,map_sub,coeff_C_mul,shift]
  simp only [coeff_mk,coeff_one,Nat.succ_ne_zero,ite_false,Nat.cast_succ]
  cases i with
  | zero =>
    simp only [Nat.cast_zero, ite_true,u0,g0]
    rw [ha]
    linarith only [mh, congrArg (fun t : ℝ => t*((m:ℝ)-1)*U 1) mh]
  | succ i =>
    simp only [Nat.succ_ne_zero, ite_false]
    have q := congrArg (fun t : ℝ => (m:ℝ)*t) (last (i+1) (by omega) (by omega))
    linarith only [q,congrArg (fun t : ℝ => t*(↑(i+1:ℕ)-1)*U (i+1)) mh,
      congrArg (fun t : ℝ => t*(↑(i+1:ℕ)+1)*U (i+1+1)) mh]

private def V (w : ℕ → ℝ) : Series := geom * X - PowerSeries.mk w

private theorem log_bridge (u0 : U 0=0) (w0 : w 0=0)
    (logd : LogDeriv U w (m-1)) :
    Through (m-1) (D (PowerSeries.mk U)) ((1-PowerSeries.mk U)*PowerSeries.mk w) := by
  rw [sub_mul,one_mul]
  rintro (_|i) hi
  · rw [coeff_D]; simp [w0,u0]
  rw [coeff_D,map_sub,convolution,sum_range_succ,sum_range_succ']
  simp only [coeff_mk,Nat.sub_self,w0,mul_zero,u0,zero_mul,add_zero]
  have t := logd (i+1) (by omega) hi
  rw [Nat.add_sub_cancel] at t
  exact eq_sub_of_add_eq t.symm

private theorem g_bridge (mh : (m:ℝ)*h=1) (w0 : w 0=0) (g0 : g 0=1)
    (step : RootStep h g w (m-1)) :
    Through (m-1) (C (m:ℝ)*D (PowerSeries.mk g)) (-(PowerSeries.mk g * V w)) := by
  have v0 : coeff 0 (V w) = 0 := by simp [V,w0]
  have v (i : ℕ) (hi : 0 < i) : coeff i (V w) = 1-w i := by
    obtain _|i := i
    · omega
    rw [V,map_sub,shift,geom,coeff_mk,coeff_mk]
  rintro (_|i) hi
  · rw [coeff_C_mul,coeff_D,map_neg,convolution]
    simp [v0]
  rw [coeff_C_mul,coeff_D,map_neg,convolution,sum_range_succ,sum_range_succ']
  simp only [coeff_mk,Nat.sub_self,v0,mul_zero,g0,one_mul,add_zero,Nat.sub_zero,v _ (Nat.succ_pos i)]
  have q : (∑ j ∈ range i, g (j+1)*coeff (i+1-(j+1)) (V w)) = cross g w (i+1) := by
    unfold cross
    rw [Nat.add_sub_cancel]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [v _ (by omega)]
  rw [q]
  have t := congrArg (fun t : ℝ => (m:ℝ)*t) (step (i+1) (by omega) hi)
  rw [← mul_assoc (m:ℝ) h,mh,one_mul] at t
  rw [add_comm (cross _ _ _),← t,mul_neg,mul_neg,neg_neg]

theorem shooting_bridge (hm : 0 < m) (mh : (m:ℝ)*h=1)
    (u0 : U 0=0) (w0 : w 0=0) (g0 : g 0=1) (ha : a=1+h*(1+((m:ℝ)-1)*U 1))
    (logd : LogDeriv U w (m-1)) (step : RootStep h g w (m-1))
    (last : ∀ i : ℕ, 0 < i → i < m →
      (1-i*h+h)*U i + a*g i = (1-i*h-h)*U (i+1)) :
    ∃ S : Series, coeff 0 S = 1 ∧ Identity m m a S (PowerSeries.mk g) ∧
      RootEq m (m-1) S (PowerSeries.mk g) := by
  let S := (1-PowerSeries.mk U)*geom
  have e : S*(1-X) = 1-PowerSeries.mk U := by unfold S; rw [mul_assoc,geom_eq,mul_one]
  refine ⟨S, by simp [S,geom,u0],bridge_identity hm mh u0 g0 ha last e,?_⟩
  have ds : Through (m-1) (D S) (S * V w) := by
    apply (through_mul_iff (H:=1-X) (by simp)).mp
    rw [differentiated e,show S*V w*(1-X)=S*X-(1-PowerSeries.mk U)*PowerSeries.mk w by
      rw [← e,V]
      calc
        _ = S*X*(geom*(1-X))-S*(1-X)*PowerSeries.mk w := by ring
        _ = _ := by rw [geom_eq,mul_one]]
    intro k hk
    rw [map_sub,map_sub,log_bridge u0 w0 logd k hk]
  intro k hk
  rw [map_add,← mul_assoc, mul_comm (PowerSeries.mk g) (D S),
    (g_bridge mh w0 g0 step).mul S k hk,ds.mul (PowerSeries.mk g) k hk,
    neg_mul,map_neg,show S*V w*PowerSeries.mk g = PowerSeries.mk g*V w*S by ring,
    neg_add_cancel,map_zero]

end
end Chet.Large
