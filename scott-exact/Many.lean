module

public import Diagonal

@[expose] public section

open Set MeasureTheory
noncomputable section
namespace TwoColours
open Binomial

lemma int_power (a : ℕ) (ha : 1 ≤ a) (y : ℝ) :
    (∫ u in (0:ℝ)..y, u^(a-1)) = y^a / a := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hd (u : ℝ) : HasDerivAt (fun x : ℝ => x^a / a) (u^(a-1)) u :=
    (((hasDerivAt_id' u).pow a).div_const (a:ℝ)).congr_deriv (by field_simp)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((show Continuous (fun u : ℝ => u^(a-1)) by fun_prop).intervalIntegrable 0 y)
  simpa [zero_pow (show a ≠ 0 by omega)] using he

variable {r a b : ℕ} {δ y : ℝ}

lemma primitive_bound (ha : 1 ≤ a) (_har : a ≤ r-1) (_hb : b ≤ r-1-a)
    (hy : y ∈ Icc 0 δ) :
    ((r-1-a).choose b:ℝ) * primitive (r-1) (a+b-1) y ≤
      Binomial.envelope (r-1-a) b δ * (y^a / (a:ℝ)) := by
  rw [primitive,← int_power a ha y,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hy.1
    ((show Continuous (fun u : ℝ => ((r-1-a).choose b:ℝ) *
      (u^(a+b-1)*(1-u)^(r-1-(a+b-1)-1))) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun u : ℝ => Binomial.envelope (r-1-a) b δ * u^(a-1)) by fun_prop).intervalIntegrable _ _)
  intro u hu
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (majorant (r-1-a) b (show u ∈ Icc 0 δ from ⟨hu.1,hu.2.trans hy.2⟩)) (pow_nonneg hu.1 _))
  rw [prob,show a+b-1 = a-1+b by omega,show r-1-(a-1+b)-1 = r-1-a-b by omega,pow_add]
  ring

lemma diagonal_bound (ha : 1 ≤ a) (har : a ≤ r-1) (hb : b ≤ r-1-a)
    (hy : y ∈ Icc 0 δ) (hd : δ < 1) :
    ((r-1-a).choose b:ℝ) * diagonal r (a+b-1) y ≤
      Binomial.envelope (r-1-a) b δ * y^(a-1) * (1-y+(r:ℝ)*y/(a:ℝ)) := by
  have h := mul_le_mul_of_nonneg_right (majorant (r-1-a) b hy)
    (mul_nonneg (pow_nonneg hy.1 (a-1)) (sub_nonneg.mpr (hy.2.trans hd.le)))
  have hi := mul_le_mul_of_nonneg_left (primitive_bound ha har hb hy) (Nat.cast_nonneg (α := ℝ) r)
  have he : y^(a-1)*y = y^a := by rw [← pow_succ,Nat.sub_add_cancel ha]
  unfold diagonal
  rw [show a+b-1 = a-1+b by omega,pow_add,
    show r-1-(a-1+b) = r-1-a-b+1 by omega,pow_succ]
  rw [show a+b-1 = a-1+b by omega] at hi
  unfold prob at h
  rw [← he] at hi
  simp only [div_eq_mul_inv] at hi ⊢
  linarith only [h,hi]


variable {C : Clock r} {R : ℝ → ℝ} {z : Prices} {dh dy m : ℝ → ℝ} {v p : ℝ}

lemma extra_bound (h : Shape C R z) (s : SmoothClock C dh dy m)
    (ha : 2 ≤ a) (_har : a ≤ r-1) (_hb : b ≤ r-1-a)
    (hv : v ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1) (hle : v ≤ p)
    (hy : eta C v ≤ δ) (hd : δ < 1) {K : ℝ}
    (hk : R p * eta C p * ((1-p)/(1-v))^2 ≤ K) :
    ((r-1-a).choose b:ℝ) * extra C R z dh (a+b-1) p v ≤
      Binomial.envelope (r-1-a) b δ * dh v * K * eta C v^(a-2) := by
  let q := (1-p)/(1-v)
  let y := eta C v
  let n := r-1-a
  have hq : 0 ≤ q := div_nonneg (sub_pos.mpr hp.2).le (sub_pos.mpr hv.2).le
  have hq' : q ≤ 1 := (div_le_one (sub_pos.mpr hv.2)).mpr (sub_le_sub_left hle _)
  have hr := h.nn p hp
  have hn := eta_nn C hp
  have hy' := eta_nn C hv
  have hu := sub_nonneg.mpr (hy.trans hd.le)
  have hv' := s.dh_nn hv
  have hK : 0 ≤ K := (show 0 ≤ R p * eta C p * q^2 by positivity).trans hk
  have h1 := pow_le_pow_of_le_one hq hq' (show 2 ≤ a+b-1+1 by omega)
  have h2 := pow_le_pow_left₀ hn
    (h.anti (Ioo_subset_Ico_self hv) (Ioo_subset_Ico_self hp) hle) (a-2+b)
  have h3 : eta C p^(a+b-1) ≤ eta C p * y^(a-2+b) := by
    rw [show a+b-1 = a-2+b+1 by omega,pow_succ']
    exact mul_le_mul_of_nonneg_left h2 hn
  have h4 : q^(a+b-1+1)*eta C p^(a+b-1)*R p ≤ K*y^(a-2+b) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul h1 h3 (by positivity) (by positivity)) hr).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hk (pow_nonneg hy' (a-2+b)))
    unfold y q
    ring
  have h5 := majorant n b (show y ∈ Icc 0 δ from ⟨hy',hy⟩)
  have h6 : 0 ≤ 1-y := hu
  have h7 : 0 ≤ y := hy'
  unfold extra
  rw [show r-1-(a+b-1)-1 = n-b by unfold n; omega]
  split
  · calc
      _ ≤ (n.choose b:ℝ) * (dh v * (1-y)^(n-b)) * (K*y^(a-2+b)) := by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h4 (by positivity))
        unfold n y q
        ring
      _ = prob n b y * dh v * K * y^(a-2) := by rw [prob,pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h5 hv') hK) (pow_nonneg hy' _)
  · have he := (nn n b (show y ∈ Icc 0 1 from ⟨hy',hy.trans hd.le⟩)).trans h5
    rw [mul_zero,mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg he hv') hK) (pow_nonneg hy' _)

end TwoColours
