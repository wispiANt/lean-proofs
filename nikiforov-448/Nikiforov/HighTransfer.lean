module

public import Nikiforov.Perron
public import Nikiforov.Secant

@[expose] public section
open Finset
noncomputable section
namespace Nikiforov.Balanced
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (z : ι → ℝ) (a b : ι)
def W (i : ι) := weight (z a) (z b) (lam z i) (vec z i a) (vec z i b)

variable (hz : ∀ i, 0 ≤ z i) (hy : 0 < z b) (h : z b < z a)
include hy h

theorem weight_sign (i : ι) :
    (0 < 2*lam z i+z a+z b → 0 ≤ W z a b i) ∧
    (2*lam z i+z a+z b < 0 → W z a b i ≤ 0) := by
  by_cases h₁ : lam z i = -z a
  · exact ⟨fun e => by linarith, fun _ => ((repeated z i a b hy h).1 h₁).2.2⟩
  by_cases h₂ : lam z i = -z b
  · exact ⟨fun _ => ((repeated z i a b hy h).2 h₂).2.2, fun e => by linarith⟩
  rw [W, away hy h (coordinate z i a) (coordinate z i b) (fun e => h₁ (by linarith)) (fun e => h₂ (by linarith))]
  constructor
  · intro ht; positivity
  intro ht
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht.le)
    (by positivity)

include hz

theorem perron_weight {i : ι} (hi : 0 < lam z i) : 0 < W z a b i := by
  have ha := hy.trans h
  have hc := overlap_ne z hz hi
  have ht : 0 < 2*lam z i+z a+z b := by positivity
  rw [W, away hy h (coordinate z i a) (coordinate z i b) (by positivity) (by positivity)]
  positivity

omit hy h in
private theorem rest_nonneg (hne : a ≠ b) :
    0 ≤ ((∑ i, z i)-z a-z b)^2 - ((∑ i, z i^2)-z a^2-z b^2) := by
  have hb := mem_erase.mpr ⟨hne.symm,mem_univ b⟩
  rw [← sum_erase_eq_sub (mem_univ a), ← sum_erase_eq_sub hb,
    ← sum_erase_eq_sub (f := fun i => z i^2) (mem_univ a),
    ← sum_erase_eq_sub (f := fun i => z i^2) hb]
  apply sub_nonneg.mpr
  rw [sq, Finset.sum_mul]
  exact sum_le_sum fun i hi => by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hz j) hi) (hz i)

set_option maxHeartbeats 1000000 in
theorem high_transfer {p : ℝ} (hp : 4 ≤ p) :
    0 < ∑ i, W z a b i * |lam z i|^(p-2) := by
  obtain ⟨k,hk⟩ := pos_exists z hz hy h
  by_cases hn : ∀ i, 0 ≤ W z a b i
  · exact sum_pos' (fun i _ => mul_nonneg (hn i) (by positivity))
      ⟨k,mem_univ _,mul_pos (perron_weight z a b hz hy h hk)
        (Real.rpow_pos_of_pos (abs_pos.mpr hk.ne') _)⟩
  push Not at hn
  obtain ⟨j,hj⟩ := hn
  let m := (z a+z b)/2
  have hm : 0 < m := by dsimp [m]; linarith
  have hj' : lam z j ≤ -m := by
    dsimp [m]
    by_contra! hh
    exact hj.not_ge ((weight_sign z a b hy h j).1 (by linarith))
  have hkj : k ≠ j := by rintro rfl; linarith
  have hsq : m^2 ≤ lam z j^2 := by nlinarith
  have hbound (i : ι) : lam z i^2 ≤ lam z k^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_le z hz hk i) 2
  have hlt : m^2 < lam z k^2 := by
    by_contra! he
    have heq : lam z j = -m := by nlinarith [hbound j]
    have heq' : 2*lam z j+z a+z b = 0 := by dsimp [m] at heq; linarith
    dsimp [m] at heq
    rw [W, away hy h (coordinate z j a) (coordinate z j b) (by linarith) (by linarith),
      heq', mul_zero, zero_div] at hj
    exact lt_irrefl _ hj
  have hmoment : m^2 ≤ ∑ i, W z a b i * lam z i ^ 2 := by
    have hpair : lam z j^2 + lam z k^2 ≤ ∑ i, lam z i ^ 2 := by
      rw [← sum_erase_add _ _ (mem_univ k)]
      exact add_le_add_left (single_le_sum (fun i _ => sq_nonneg (lam z i))
        (mem_erase.mpr ⟨Ne.symm hkj,mem_univ _⟩)) _
    unfold W
    rw [fourth_transfer z hz a b hy h, ← second_moment z hz]
    have hab : a ≠ b := by rintro rfl; exact lt_irrefl _ h
    linarith [rest_nonneg z a b hz hab]
  have hs := secant (show 1 ≤ (p-2)/2 by linarith) (pow_pos hm 2) hlt
    (fun i => lam z i^2) (W z a b) (fun i => sq_nonneg _) hbound
    (fun i hi => (weight_sign z a b hy h i).1 (by
      change lam z i^2 < m^2 at hi
      have : -m < lam z i := by nlinarith
      dsimp [m] at this
      linarith))
    (fun i hi hu => (weight_sign z a b hy h i).2 (by
      have hn : lam z i ≤ 0 := le_of_not_gt fun hpos =>
        hu.ne (by rw [unique_pos z hz hpos hk])
      change m^2 < lam z i^2 at hi
      have : lam z i < -m := by nlinarith
      dsimp [m] at this
      linarith))
    (weight_sum z hz a b hy h) hmoment
  refine lt_of_lt_of_le (Real.rpow_pos_of_pos (pow_pos hm 2) ((p-2)/2)) (hs.trans ?_)
  apply le_of_eq
  exact sum_congr rfl fun i _ => by
    rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg _), Nat.cast_ofNat,
      show 2*((p-2)/2) = p-2 by ring]

end Nikiforov.Balanced
