module

public import FlatPrice
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open Set TwoColours MeasureTheory
noncomputable section
namespace AllColours.Large

lemma primitive_bound {d n i : ℕ} (hd : 1 ≤ d) (hi : d+i ≤ n)
    {z M : ℝ} (hz : 0 ≤ z) (hm : ∀ x ∈ Icc (0:ℝ) z, prob (n-d) i x ≤ M) :
    ((n-d).choose i:ℝ) * primitive n (d+i-1) z ≤ z^d / d * M := by
  rw [primitive,← intervalIntegral.integral_const_mul]
  have he : z^d / d * M = ∫ x in (0:ℝ)..z, x^(d-1) * M := by
    rw [intervalIntegral.integral_mul_const,integral_pow,
      Nat.sub_add_cancel hd,zero_pow (by omega : d ≠ 0),sub_zero]
    rw [← Nat.cast_add_one,Nat.sub_add_cancel hd]
  rw [he]
  apply intervalIntegral.integral_mono_on hz
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro x hx
  have h := mul_le_mul_of_nonneg_left (hm x hx) (pow_nonneg hx.1 (d-1))
  unfold prob at h
  rw [show d+i-1 = d-1+i by omega,show n-(d-1+i)-1 = n-d-i by omega,pow_add]
  exact le_trans (le_of_eq (by ring)) h

lemma flat_kernel {r d i : ℕ} (hd : 1 ≤ d) (hi : d+i ≤ r-1)
    {z M c : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (hc : 0 ≤ c)
    (hm : ∀ x ∈ Icc (0:ℝ) z, prob (r-1-d) i x ≤ M) :
    mult r d i * ((1-z)*z^(d+i-1)*(1-z)^(r-1-(d+i-1)-1) +
      c*primitive (r-1) (d+i-1) z) ≤
    d*z^(d-1)*(1-z+c*z/d)*M := by
  have h0 := hz.1
  have h1 := sub_nonneg.mpr hz.2
  have h := primitive_bound hd hi hz.1 hm
  have ht := hm z ⟨hz.1,le_rfl⟩
  have he : z^d = z^(d-1)*z := by rw [← pow_succ,Nat.sub_add_cancel hd]
  rw [he] at h
  unfold mult
  unfold prob at ht
  rw [show r-1-(d+i-1)-1 = r-1-d-i by omega,
    show d+i-1 = d-1+i by omega,pow_add]
  have h2 := mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ (d:ℝ) * z^(d-1) * (1-z))
  rw [show d+i-1 = d-1+i by omega] at h
  linear_combination h2 + (d:ℝ)*c * h

theorem flat_weighted {r d i : ℕ} (hd : 1 ≤ d) (hi : d+i ≤ r-1)
    {z A c L u W : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (hc : 0 ≤ c)
    (hA : A ≤ 2*Real.exp (-u/4)) (h0 : 0 ≤ A) (hx : r*z ≤ u+1/L)
    (hu : 0 ≤ u) (hL : 32 ≤ L) (heq : L^2 = r) (hz2 : z ≤ 67/100) (hw : 0 ≤ W)
    (pref : W * (d*z^(d-1)*(1-z+c*z/d)) ≤ 58/5/(r:ℝ)) :
    W * A * (mult r d i * ((1-z)*z^(d+i-1)*(1-z)^(r-1-(d+i-1)-1) +
      c*primitive (r-1) (d+i-1) z)) ≤ earlyCap r L i := by
  have cont : Continuous (prob (r-1-d) i) := by unfold prob; fun_prop
  obtain ⟨x,hx',hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hz.1) cont.continuousOn
  have hx1 := hx'.2.trans hz.2
  have hp : 0 ≤ prob (r-1-d) i x := by
    have := hx'.1
    have := sub_nonneg.mpr hx1
    unfold prob
    positivity
  have hN : (↑(r-1-d:ℕ):ℝ) ≤ r := by exact_mod_cast (show r-1-d ≤ r by omega)
  have hb := flatEarly (N := r-1-d) (i := i) (by omega) ⟨hx'.1,hx1⟩ (hx'.2.trans hz2) hA h0
    ((mul_le_mul hN hx'.2 hx'.1 (by positivity)).trans hx) hu hL r heq
  have hk := flat_kernel hd hi hz hc (M := prob (r-1-d) i x) (fun y hy => hm hy)
  refine (mul_le_mul_of_nonneg_left hk (mul_nonneg hw h0)).trans ?_
  refine le_trans ?_ hb
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right pref (mul_nonneg h0 hp))

lemma prefactor {r d : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    {v E z c m u L : ℝ} (hv : 0 < v) (hE : v ≤ E) (hE' : E ≤ 67/100)
    (hz : z = (E-v)/(1-v)) (hc : 0 ≤ c) (hc' : c*z ≤ 9/10)
    (hm : (r:ℝ)/2 ≤ m) (_hx : r*z ≤ u+1/L) (_hu : 0 ≤ u) (_hL : 32 ≤ L) :
    v/(E^d*(1-v)*m) * (d*z^(d-1)*(1-z+c*z/d)) ≤ 58/5/(r:ℝ) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hm' : 0 < m := by linarith
  have hE0 := hv.trans_le hE
  have hq : 0 < 1-v := by linarith
  have hz0 : 0 ≤ z := hz ▸ div_nonneg (sub_nonneg.mpr hE) hq.le
  have he : E-z = v*(1-z) := by rw [hz]; field_simp; ring
  have hz1 : z ≤ E := by rw [hz,div_le_iff₀ hq]; nlinarith
  have key : (E-z) * z^(d-1) * d ≤ E^d := by
    have h := sub_nonneg.mpr hz1
    calc
      _ = (E-z)^1 * z^(d-1) * (d.choose 1:ℝ) := by simp
      _ ≤ (E-z+z)^d := by
        rw [add_pow]
        exact Finset.single_le_sum (f := fun i => (E-z)^i*z^(d-i)*(d.choose i:ℝ))
          (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))
      _ = _ := by rw [sub_add_cancel]
  rw [he] at key
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have h2 : v*z^(d-1) ≤ E^d := by
    refine (mul_le_mul hE (pow_le_pow_left₀ hz0 hz1 (d-1)) (by positivity) hE0.le).trans_eq ?_
    rw [← pow_succ',Nat.sub_add_cancel hd]
  have bound : v*(d*z^(d-1)*(1-z+c*z/d)) ≤ E^d*(1+9/10) := by
    rw [show v*(d*z^(d-1)*(1-z+c*z/d)) =
        v*(1-z)*z^(d-1)*d + v*z^(d-1)*(c*z) by field_simp,mul_add,mul_one]
    exact add_le_add key (mul_le_mul h2 hc'
      (by positivity) (by positivity))
  have h3 : (r:ℝ)*(1+9/10) ≤ 58/5*((1-v)*m) := by
    nlinarith only [hm,mul_le_mul_of_nonneg_right (show v ≤ 67/100 by linarith) hm'.le,hr']
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hr']
  exact (mul_le_mul_of_nonneg_right bound hr'.le).trans
    (by linarith only [mul_le_mul_of_nonneg_left h3 (pow_nonneg hE0.le d)])

end AllColours.Large
