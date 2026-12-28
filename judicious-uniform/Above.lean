module

public import FlatDensity

@[expose] public section

open Set TwoColours
noncomputable section
namespace AllColours.Large
variable {r : ℕ} {C : Clock r} {D : Rates} {a b p v : ℝ}

lemma rate_above (hr : 1 ≤ r) (j : ℕ) (hp : p ∈ Ioo (0:ℝ) 1)
    (hv : C.h v = v) (he : C.h p = p) (dh : D.dh v = 1)
    (de : D.dη v = 0) (hR : D.R p = 0) :
    rate C D b j p v = multiplier r b D.H p * 2^r * (1-p)^(j+1) * (0:ℝ)^j *
      (1-v)^(r-1-j-1) := by
  rw [rate,Rates.extra,refusal,weight_eq C D b hr j hp]
  simp [Rates.density,ordinary,eta,hv,he,dh,de,hR,primitive]

lemma rate_zero (ht0 : 0 ≤ a/b) (hr : 2 ≤ r) (hp : p ∈ Ioo (0:ℝ) 1) (hv : v < p)
    (h : C.h v = v) (he : C.h p = p) (dh : D.dh v = 1)
    (de : D.dη v = 0) (hR : D.R p = 0)
    (hf : 0 ≤ multiplier r b D.H v)
    (ht : multiplier r b D.H p ≤ (a/b)*multiplier r b D.H v)
    (hy : potential r b D.H v ≤ y C a v) :
    rate C D b 0 p v ≤ y C a v / (1-v) * (a/b) := by
  have hq := sub_pos.mpr (hv.trans hp.2)
  have hq' := sub_pos.mpr hp.2
  rw [rate_above (by omega) _ hp h he dh de hR,pow_zero,mul_one,Nat.zero_add,pow_one,
    Nat.sub_zero,div_mul_eq_mul_div,le_div_iff₀ hq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hy ht0)
  rw [potential,show (1-v)^r = (1-v)*(1-v)^(r-1-1)*(1-v) by
    rw [← pow_succ',← pow_succ,show r-1-1+1+1 = r by omega]]
  have hh := mul_le_mul ht (sub_le_sub_left hv.le 1) hq'.le (by positivity)
  linear_combination (2:ℝ)^r * (1-v)^(r-1-1) * (1-v) * hh

theorem above {d i : ℕ} (hd : 1 ≤ d) (hi : d+i ≤ r-1) (ha : 0 < a) (hb0 : 0 < b)
    {m L : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) p)
    (hL : 32 ≤ L) (hm : (a/b)*L/13 ≤ (1-v)*m)
    (h : C.h v = v) (he : C.h p = p) (dh : D.dh v = 1)
    (de : D.dη v = 0) (hR : D.R p = 0)
    (hf : 0 ≤ multiplier r b D.H v)
    (ht : multiplier r b D.H p ≤ (a/b)*multiplier r b D.H v)
    (hy : potential r b D.H v ≤ y C a v) :
    mult r d i * charge C d (rate C D b (d+i-1)) p v ≤
      2^r*a^r * earlyCap r L i * (C.β v*m/v) := by
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans hp.2⟩
  have hq := sub_pos.mpr hv'.2
  have hv0 := hv.1
  have hl : 0 < L := by linarith
  have hx : 0 < a/b*L/13 := by positivity
  have hm' : 0 < m := pos_of_mul_pos_right (by linarith : 0 < (1-v)*m) hq.le
  have hb : 0 < C.β v := one_div_pos.mpr (C.bpos hv')
  have hh := C.hpos (Ioo_subset_Icc_self hv')
  by_cases hj : d+i-1 = 0
  · obtain ⟨rfl,rfl⟩ : d = 1 ∧ i = 0 := by omega
    rw [hj,show mult r 1 0 = 1 by simp [mult],one_mul,charge]
    refine (mul_le_mul_of_nonneg_left (rate_zero (div_pos ha hb0).le (by omega) hp hv.2 h he dh de hR hf ht hy)
      (by positivity : 0 ≤ (2:ℝ)^r*C.h v^(r-1-1))).trans ?_
    rw [scale_flat (by omega) ha hv' hm',pow_one,h]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [earlyCap,↓reduceIte]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    field_simp at hm ⊢
    linarith
  · rw [charge,rate_above (by omega) _ hp h he dh de hR,zero_pow hj,mul_zero,
      zero_mul,mul_zero,mul_zero]
    unfold earlyCap
    split_ifs <;> positivity

end AllColours.Large
