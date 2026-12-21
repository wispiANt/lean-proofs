module

public import Mathlib.Algebra.Order.Ring.Pow
public import Many.Boundary

@[expose] public section

open Finset
namespace EF
variable {p x : ℝ} {r n i : ℕ}

lemma fullS (w : ℝ) (n : ℕ) : S w n n = (1+w)^n := by
  have e : low (univ : PointSet n) n = univ.powerset := by
    ext X
    simp [mem_low,card_finset_fin_le]
  have hh := weight_low w (univ : PointSet n) n
  rw [e,card_univ,Fintype.card_fin] at hh
  rw [← hh]
  simpa [weight,add_comm] using sum_pow_mul_eq_add_pow w 1 (univ : PointSet n)

lemma fullC (hp : 0 < p) (n : ℕ) : cdf p n n = 1 := by
  rw [cdf, fullS, ← mul_pow, show p*(1+odds p) = 1 by unfold odds; field_simp; ring, one_pow]

lemma cdf_mono (hp : 0 < p) (hu : p < 1) (n : ℕ) : Monotone (cdf p n) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [cdf_rank]
  have := sub_pos.mpr hu
  unfold point odds
  exact le_add_of_nonneg_right (by positivity)

lemma model_lt (hp : 0 < p) (hu : p < 1) (hr : 3 ≤ r) (i : ℕ) : model p r i < 1 := by
  have h : i ≤ r*i := Nat.le_mul_of_pos_left _ (by omega)
  have hi : i+1 ≤ 1+r*i := by omega
  calc
    _ < cdf p (1+r*i) (i+1) := by
      rw [cdf_rank]; exact lt_add_of_pos_right _ (point_pos hp hu hi)
    _ ≤ cdf p (1+r*i) (1+r*i) := cdf_mono hp hu _ hi
    _ = _ := fullC hp _

lemma tilt (hq : 0 < 1-p) (hr : 3 ≤ r) (hc : (1-p)*r < 1) :
    ∃ x : ℝ, 1 < x ∧ (p+(1-p)*x)^r < x := by
  have hr' : (0:ℝ) < r := by positivity
  obtain ⟨x,hx,hx'⟩ := exists_between (show (1:ℝ) < 1 / ((1-p)*r) by
    rw [lt_div_iff₀ (by positivity)]; linarith)
  rw [lt_div_iff₀ (by positivity)] at hx'
  let y := p+(1-p)*x
  have hy : 1 < y := by unfold y; nlinarith
  have hy' : 0 < y := by linarith
  have hi : 0 < y⁻¹ := by positivity
  have h1 := one_add_mul_le_pow (show -2 ≤ y⁻¹-1 by linarith) r
  rw [show 1 + (y⁻¹-1) = y⁻¹ by ring,inv_pow] at h1
  have h2 : x * (1+r*(y⁻¹-1)) > 1 := by
    have h3 : 1-y⁻¹ ≤ y-1 := by
      field_simp
      nlinarith [sq_nonneg (y-1)]
    have h4 : y-1 = (1-p)*(x-1) := by unfold y; ring
    have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ x*r by nlinarith)
    rw [h4] at h5
    nlinarith only [h5, mul_lt_mul_of_pos_right hx' (sub_pos.mpr hx)]
  refine ⟨x,hx,?_⟩
  change y^r < x
  have := h2.trans_le (mul_le_mul_of_nonneg_left h1 (by linarith))
  rwa [← div_eq_mul_inv, lt_div_iff₀ (by positivity),one_mul] at this

lemma geometric (hp : 0 < p) (hu : p < 1) (hx : 1 < x) (hi : i ≤ n) :
    (1-cdf p n i)*x^(i+1) ≤ (p+(1-p)*x)^n := by
  let w := odds p
  have hw : 0 < w := div_pos (sub_pos.mpr hu) hp
  have hx' : 0 < x := by linarith
  have bound (j : ℕ) (hj : i ≤ j) :
      (cdf p n j - cdf p n i)*x^(i+1) ≤ p^n * S (w*x) n j := by
    induction j, hj using Nat.le_induction with
    | base =>
      rw [sub_self,zero_mul]
      unfold S
      positivity
    | succ j hj ih =>
      rw [cdf_rank,add_sub_right_comm,add_mul,S,sum_range_succ,mul_add]
      refine add_le_add ih ?_
      rw [mul_pow w, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx.le (Nat.succ_le_succ hj))
        (by change 0 ≤ p^n * _ * w^(j+1); positivity)
  have h := bound n hi
  rwa [fullC hp,fullS,← mul_pow,show p*(1+w*x) = p+(1-p)*x by
    unfold w odds; field_simp] at h

lemma earlier (hp : 0 < p) (hu : p < 1) (hr : 3 ≤ r) (hc : (1-p)*r < 1)
    {v : ℝ} (hv : v < 1) : ∃ D : ℕ, ∀ j ≥ D, v < model p r j := by
  obtain ⟨x,hx,ht⟩ := tilt (sub_pos.mpr hu) hr hc
  let y := p+(1-p)*x
  have hx' : 0 < x := by linarith
  have hq := sub_pos.mpr hu
  have hy : 0 < y := by unfold y; positivity
  have hyx : y/x ≤ 1 := by
    rw [div_le_iff₀ hx']; unfold y; nlinarith
  have hb : y^r/x < 1 := by rwa [div_lt_iff₀ hx',one_mul]
  obtain ⟨D,hD⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hv) hb
  refine ⟨D,fun j hj => ?_⟩
  have h : j ≤ r*j := Nat.le_mul_of_pos_left _ (by omega)
  have h1 := geometric hp hu hx (by omega : j ≤ 1+r*j)
  have h2 : 1-model p r j ≤ (y/x)*(y^r/x)^j := by
    rw [div_pow, div_mul_div_comm, ← pow_mul,  mul_comm x, ← pow_succ,
      le_div_iff₀ (by positivity)]
    simpa [pow_add, pow_one,model,y] using h1
  have h3 := pow_le_pow_of_le_one (show 0 ≤ y^r/x by positivity) hb.le hj
  have h4 := h2.trans ((mul_le_of_le_one_left (by positivity) hyx).trans h3)
  linarith

theorem fixedBias (r : ℕ) (hr : 3 ≤ r) (p : ℝ) (hp : (r-1 : ℝ)/r < p) (hu : p < 1) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ i, μ p (G (r*d) r 1 i) < μ p (H (r*d) r d) := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  rw [div_lt_iff₀ (by linarith)] at hp
  have hp' : 0 < p := by nlinarith
  have hc : (1-p)*r < 1 := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt ((1-p)*(1+r)/(1-(1-p)*r))
  rw [div_lt_iff₀ (by linarith)] at hk
  have big (j : ℕ) (hj : k ≤ j) : (1-p)*(1+r*((j:ℝ)+1)) < j := by
    have he : (k:ℝ) ≤ j := by exact_mod_cast hj
    linarith [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hc.le)]
  obtain ⟨a,_,ha⟩ := exists_max_image (range (k+1)) (model p r)
    ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨D,hD⟩ := earlier hp' hu hr hc (model_lt hp' hu hr a)
  refine ⟨D+k+1, ?_⟩
  rintro (_|j) hj i
  · omega
  have last := strictLast hp' hu hr (big j (by omega))
  have fit : 1+r*j ≤ r*(j+1) := by rw [Nat.mul_add]; omega
  have hr0 : 0 < r := by omega
  apply lt_of_le_of_lt _ last
  by_cases hi : i ≤ j
  · rw [gMass hp' hr0 ((Nat.add_le_add_left (Nat.mul_le_mul_left r hi) 1).trans fit)]
    by_cases h : k ≤ i
    · clear last fit hj
      induction j, hi using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih => exact ih.trans (nextModel hp' hu hr (big j (h.trans hj)))
    exact (ha i (mem_range.mpr (by omega))).trans (hD j (by omega)).le
  · have sub := overlong (r*(j+1)) r 1 (j+1) i hr0 (by decide) (by omega) (by omega) (by omega)
    simpa only [Nat.succ_sub_one,gMass hp' hr0 fit] using monoMass hp' hu sub

end EF
