module

public import LargeBinomial

@[expose] public section

open Set TwoColours
noncomputable section
namespace AllColours
variable {r : ℕ} (C : Clock r) (D : Rates) (a b : ℝ)

def ratio (p : ℝ) := potential r b D.H p / y C a p

def ell (d k : ℕ) (p : ℝ) :=
  ratio C D a b p * D.R p / C.h p^d * eta C p^k * (D.z k p/(1-p))^(r-1-k)

-- Adapted from Normalize.lean.
lemma weight_eq (hr : 1 ≤ r) (j : ℕ) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    D.weight C b j p = multiplier r b D.H p * 2^r * (1-p)^(j+1) * eta C p^j := by
  have hh := C.hpos (Ioo_subset_Icc_self hp)
  have hq := sub_pos.mpr hp.2
  have he : (1-p/C.h p)^j*C.h p^j = ((1-p)*eta C p)^j := by
    rw [← mul_pow]
    congr 1
    unfold eta
    field_simp
  rw [Rates.weight,factor,show r-(r-1) = 1 by omega,pow_one,pow_succ]
  rw [mul_pow] at he
  linear_combination multiplier r b D.H p * (2:ℝ)^r * (1-p) * he

lemma late_eq (ha : 0 < a) (d k : ℕ) (hk : k ≤ r-1) (hr : 1 ≤ r)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    C.lateRate (division (D.late C b) d k) d p = 2^r*a^r * ell C D a b d k p / d := by
  have hq := sub_pos.mpr hp.2
  have h0 := hp.1
  have he : (1-p)^r = (1-p)^(k+1) * (1-p)^(r-1-k) := by
    rw [← pow_add,show k+1+(r-1-k) = r by omega]
  unfold Clock.lateRate division Rates.late ell ratio potential y
  rw [weight_eq C D b hr k hp,div_pow,div_pow,he]
  have hq' := pow_ne_zero (r-1-k) hq.ne'
  field_simp

namespace Large

theorem late_flat_eq (ha : 0 < a) {d i : ℕ} (hd : 1 ≤ d) (hi : d+i ≤ r-1)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hz : D.z (d+i) p = 1-C.h p) :
    mult r d i * C.lateRate (division (D.late C b) d (d+i)) d p =
      2^r*a^r * (ratio C D a b p * D.R p * (eta C p/C.h p)^d *
        prob (r-1-d) i (eta C p)) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hq := sub_pos.mpr hp.2
  have he : (1-C.h p)/(1-p) = 1-eta C p := by unfold eta; field_simp; ring
  rw [late_eq C D a b ha _ _ hi (by omega) hp]
  unfold mult ell prob
  rw [hz,he,div_pow,pow_add,show r-1-(d+i) = r-1-d-i by omega]
  field_simp

theorem late_bound (ha : 0 < a) {d i : ℕ} (hd : 1 ≤ d) (hi : d+i ≤ r-1)
    {p L u : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hhi : C.h p ≤ 67/100) (hL : 32 ≤ L) (hr : L^2 = r)
    (hz : D.z (d+i) p = 1-C.h p) (hh : 4/7 ≤ C.h p)
    (hx : r * eta C p ≤ u+1/L)
    (hA : ratio C D a b p ≤ 2*Real.exp (-u/4))
    (hA' : ratio C D a b p ∈ Icc (0:ℝ) 1)
    (hR : 0 ≤ D.R p) (hP : D.R p * eta C p ≤ 91/20/L)
    (hP' : 1 ≤ u → D.R p * eta C p ≤ 30/r) (hu : 0 ≤ u) (hPu : u ≤ 1 → D.R p * eta C p * u ≤ 32/r) :
    mult r d i * C.lateRate (division (D.late C b) d (d+i)) d p ≤
      2^r*a^r * lateCap L i := by
  have hh' := (C.hm (Ioo_subset_Icc_self hp) (by simp) hp.2.le).trans_eq C.h1
  have hq := sub_pos.mpr hp.2
  have he : 0 ≤ eta C p := div_nonneg (sub_nonneg.mpr (C.above p hp)) hq.le
  have he' : eta C p ≤ C.h p := by
    rw [eta,div_le_iff₀ hq]
    nlinarith only [mul_le_mul_of_nonneg_left hh' hp.1.le]
  have h0 := C.hpos (Ioo_subset_Icc_self hp)
  have hn : (↑(r-1-d:ℕ):ℝ) ≤ r := by exact_mod_cast (show r-1-d ≤ r by omega)
  have hb := flatLate (N := r-1-d) (i := i) (by omega) ⟨he,he'.trans hh'⟩ (he'.trans hhi) hA hA'.1 hA'.2
    ((mul_le_mul_of_nonneg_right hn he).trans hx) hL hr (mul_nonneg hR he) hP hP' hu hPu
  have hd' : (eta C p/C.h p)^d ≤ 7/4 * eta C p := by
    have h := pow_le_pow_of_le_one (div_nonneg he h0.le) ((div_le_one h0).mpr he') hd
    rw [pow_one] at h
    exact h.trans ((div_le_iff₀ h0).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hh he]))
  have hprob : 0 ≤ prob (r-1-d) i (eta C p) := by
    have := sub_nonneg.mpr (he'.trans hh')
    unfold prob
    positivity
  rw [late_flat_eq C D a b ha hd hi hp hz]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ hb
  have hnn := hA'.1
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd'
    (mul_nonneg hnn hR)) hprob).trans_eq (by ring)

theorem eta_flat {p L : ℝ} (hL : 32 ≤ L) (hr : 1 ≤ r) (hb : 0 < b)
    (hab : a+b = 1) (hp : p ∈ Ioo (0:ℝ) 1)
    (hh : C.h p = a+b/(r*L)) :
    r * eta C p ≤ r * max (a-p) 0 / b + 1/L := by
  have hq := sub_pos.mpr hp.2
  have hl : 0 < L := by linarith
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [eta,hh]
  rcases le_total p a with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    calc
      _ ≤ (r:ℝ) * ((a+b/(r*L)-p)/b) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
          (by linarith [show 0 < b/(r*L) by positivity]) hb (by linarith)) hr'.le
      _ = _ := by field_simp; ring
  · rw [max_eq_right (sub_nonpos.mpr h),mul_zero,zero_div,zero_add]
    have h1 : 1 ≤ (r:ℝ)*L := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hr) (by linarith)
    field_simp
    nlinarith only [hab,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h1)]

end Large
end AllColours
