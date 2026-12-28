module

public import LargeReduction
public import EntropyRoot

@[expose] public section

open Real Set TwoColours
noncomputable section
namespace AllColours.Large
variable {r : ℕ} {C : Clock r} {D : Rates} {a b p L : ℝ}

def price (C : Clock r) (p : ℝ) :=
  if p < C.h p then Entropy.rate (r-1) p (C.τ p) else 0

lemma price_ceiling (hr : 2 ≤ r) (hp : p ∈ Ioo (0:ℝ) 1) (h : p < C.h p) :
    Ceiling (r-1) (p/(1-p)) (1-C.τ p) (price C p / C.τ p) := by
  rw [price,ite_eq_left h]
  exact Entropy.rate_ceiling (by omega) hp (C.budget _ hp)

lemma entropy_bounds (n : ℕ) (p : ℝ) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    0 ≤ Entropy.rate n p t ∧ Entropy.rate n p t ≤ Entropy.scale n p ∧
    Entropy.rate n p t * (-log t) ≤ 1 := by
  have ht0 := ht.1
  have hn : 0 ≤ Entropy.scale n p := mul_nonneg (by positivity)
    (zero_le_one.trans (le_max_left _ _))
  obtain ⟨hl,he⟩ := Entropy.root_spec (mul_nonneg hn (sub_nonneg.mpr ht.2))
  have hl' := zero_lt_one.trans_le hl
  unfold Entropy.rate
  refine ⟨by positivity,(div_le_iff₀ hl').mpr ?_,?_⟩
  · exact le_trans (mul_le_of_le_one_left hn ht.2) (le_mul_of_one_le_right hn hl)
  · rw [div_mul_eq_mul_div,div_le_iff₀ hl',one_mul]
    have hx := log_le_sub_one_of_pos (inv_pos.mpr ht0)
    rw [log_inv] at hx
    have hy := mul_le_mul_of_nonneg_left hx ht0.le
    rw [mul_sub,mul_inv_cancel₀ ht0.ne',mul_one] at hy
    linarith only [mul_le_mul_of_nonneg_left hy hn,he,log_nonneg hl]

lemma price_nn (C : Clock r) (hp : p ∈ Ioo (0:ℝ) 1) : 0 ≤ price C p := by
  rw [price]
  split
  · exact (entropy_bounds _ _ (C.budget _ hp)).1
  · exact le_rfl

lemma price_le {k : ℝ} (hk : 1 ≤ k) (hp : p ∈ Ioo (0:ℝ) 1)
    (ho : p ≤ k*(1-p)) : price C p ≤ k*r := by
  have hk' := zero_lt_one.trans_le hk
  rw [price]
  split
  · refine (entropy_bounds _ _ (C.budget _ hp)).2.1.trans ?_
    rw [mul_comm k]
    exact mul_le_mul (Nat.cast_le.mpr (Nat.sub_le r 1))
      (max_le hk ((div_le_iff₀ (sub_pos.mpr hp.2)).mpr ho))
      (zero_le_one.trans (le_max_left _ _)) (by positivity)
  · positivity

lemma entropy_square (n : ℕ) (p : ℝ) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    9 * Entropy.rate n p t ^ 2 * (-log t) ≤ Entropy.scale n p := by
  let N := Entropy.scale n p
  have ht0 := ht.1
  have hn : 0 ≤ N := mul_nonneg (by positivity) (zero_le_one.trans (le_max_left _ _))
  have hf := mul_nonneg hn (sub_nonneg.mpr ht.2)
  have hl := zero_lt_one.trans_le (Entropy.root_spec hf).1
  have hd := sq_le_sq₀ (show 0 ≤ 3*√(N*(1-t)) by positivity) hl.le
  have hu := hd.mpr (Entropy.coarse hf)
  rw [mul_pow,sq_sqrt hf] at hu
  have hx := log_le_sub_one_of_pos (inv_pos.mpr ht0)
  rw [log_inv] at hx
  have hy := mul_le_mul_of_nonneg_left hx ht0.le
  rw [mul_sub,mul_inv_cancel₀ ht0.ne',mul_one] at hy
  have hz := mul_le_mul ht.2 hy (mul_nonneg ht0.le (neg_nonneg.mpr (log_nonpos ht0.le ht.2)))
    zero_le_one
  change 9*(t*N / Entropy.root (N*(1-t)))^2 * (-log t) ≤ N
  rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hu hn,mul_le_mul_of_nonneg_left hz (sq_nonneg N)]

theorem of_entropy (ha : 4/7 ≤ a) (ha' : a ≤ 2/3) (hb : 0 < b) (hab : a+b = 1)
    (hL : 32 ≤ L) (hr : L^2 = r) (hprice : D.R = price C)
    (clock : ∀ p ∈ Ioo (0:ℝ) 1, C.h p = max (a+b/(r*L)) p)
    (cut : ∀ p ∈ Ioo (0:ℝ) 1, p < C.h p → ∀ k, 1 ≤ k → k ≤ r-1 → D.z k p = 1-C.h p)
    (tilt : ∀ p ∈ Ioo (0:ℝ) 1, p < C.h p →
      let u := r * max (a-p) 0 / b
      ratio C D a b p ∈ Icc (0:ℝ) 1 ∧ ratio C D a b p ≤ 2*exp (-u/4) ∧
        9/256 * min (u^2) u ≤ -log (C.τ p)) :
    Flat C D a b L := by
  have hh : a+b/(r*L) ≤ 67/100 := by
    have hrl : 1024 ≤ (r:ℝ) := by nlinarith
    have hl : 300 ≤ (r:ℝ)*L := by nlinarith
    have hx : b/(r*L) ≤ 1/300 := (div_le_iff₀ (by linarith : 0 < (r:ℝ)*L)).mpr (by linarith)
    linarith
  refine ⟨hh,ha,hb,hab,hL,hr,?_⟩
  intro p hp hne u
  have h : p < C.h p := by
    by_contra hn
    simp [hprice,price,hn] at hne
  have he : p < a+b/(r*L) := by
    rw [clock p hp] at h
    exact (lt_max_iff.mp h).resolve_right (lt_irrefl p)
  have ht := tilt p hp h
  refine ⟨(clock p hp).trans (max_eq_left he.le),cut p hp h,ht.1,ht.2.1,?_,?_,?_,?_,?_⟩
  · rw [hprice]; exact price_nn C hp
  · intro _
    have hrl : 1024 ≤ (r:ℝ) := by nlinarith
    have hl : 12 ≤ (r:ℝ)*L := by nlinarith
    have hx : b/(r*L) ≤ 1/12 := (div_le_iff₀ (by linarith : 0 < (r:ℝ)*L)).mpr (by linarith)
    rw [hprice]
    exact price_le (by norm_num) hp (by linarith)
  · intro hu
    have hp' : p < a := by
      by_contra! hpa
      simp [u,max_eq_right (sub_nonpos.mpr hpa)] at hu
    rw [hprice]
    exact price_le (by norm_num) hp (by linarith)
  · rw [hprice,price,ite_eq_left h]
    have ht' := entropy_bounds (r-1) p (C.budget p hp)
    linarith only [mul_le_mul_of_nonneg_left ht.2.2 ht'.1,ht'.2.2]

  · intro hu
    by_cases h0 : u = 0
    · rw [h0,mul_zero]; linarith
    have hp' : p < a := by
      by_contra! hpa
      simp [u,max_eq_right (sub_nonpos.mpr hpa)] at h0
    have u0 : 0 ≤ u := by unfold u; positivity
    have hs : Entropy.scale (r-1) p ≤ (r:ℝ)*2 :=
      mul_le_mul (Nat.cast_le.mpr (Nat.sub_le r 1))
        (max_le (by norm_num) ((div_le_iff₀ (sub_pos.mpr hp.2)).mpr (by linarith)))
        (zero_le_one.trans (le_max_left _ _)) (by positivity)
    have hx := (entropy_square (r-1) p (C.budget p hp)).trans hs
    have hy : 9/256 * u^2 ≤ -log (C.τ p) := by
      rw [← min_eq_left (by nlinarith : u^2 ≤ u)]; exact ht.2.2
    rw [hprice,price,ite_eq_left h]
    have hz := mul_le_mul_of_nonneg_left hy (sq_nonneg (Entropy.rate (r-1) p (C.τ p)))
    apply le_of_sq_le_sq _ (by linarith)
    nlinarith only [hx,hz,hr,sq_nonneg L]

end AllColours.Large
