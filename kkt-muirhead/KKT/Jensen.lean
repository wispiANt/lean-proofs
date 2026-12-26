module

public import KKT.Base

@[expose] public section

/-!
# From the one-negative comparison to all balanced tuples

Deleting one negative leaves exactly m slots for the nonnegative parts.
Jensen gives a single contribution, which we split in proportion to the
magnitudes of the negative parts.
-/

namespace KKT
open Finset

private lemma split_weight {m S w : ℝ} (hm : 0 < m) (hs : 0 < S) (hw : 0 < w)
    (hle : w ≤ S) (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Set.Ici 0) f) (hf0 : f 0 = 0)
    (hp : ∀ u : ℝ, 0 < u → m * f u + f (-m * u) < 0) :
    w / S * (m * f (S / m)) + f (-w) < 0 := by
  have h := hf.2 (show S / m ∈ Set.Ici (0 : ℝ) from (div_pos hs hm).le)
    (show (0 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl)
    (div_pos hw hs).le (sub_nonneg.mpr ((div_le_one hs).mpr hle)) (by ring)
  simp only [smul_eq_mul, hf0, mul_zero, add_zero] at h
  rw [show w / S * (S / m) = w / m by field_simp] at h
  have h' := hp (w / m) (div_pos hw hm)
  rw [show -m * (w / m) = -w by field_simp] at h'
  rw [mul_left_comm]
  exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left h hm.le) le_rfl) h'

theorem balanced (m : ℕ) (hm : 2 ≤ m) (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (hf0 : f 0 = 0) (hp : ∀ u : ℝ, 0 < u → (m : ℝ) * f u + f (-(m : ℝ) * u) < 0)
    (u : Fin (m+1) → ℝ) (hs : ∑ i, u i = 0) (hne : ¬ ∀ i, u i = 0) :
    ∑ i, f (u i) < 0 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨k, hk⟩ : ∃ k, u k < 0 := by
    by_contra! h
    exact hne (fun i => (sum_eq_zero_iff_of_nonneg (fun j _ => h j)).mp hs i (mem_univ i))
  let v i := max (u i) 0
  let w i := max (-u i) 0
  have hw (i) : 0 ≤ w i := le_max_right _ _
  have hwk : 0 < w k := lt_of_lt_of_le (neg_pos.mpr hk) (le_max_left _ _)
  have hvk : v k = 0 := max_eq_right hk.le
  let S := ∑ i, w i
  have hiS (i) : w i ≤ S := single_le_sum (fun j _ => hw j) (mem_univ i)
  have hS : 0 < S := hwk.trans_le (hiS k)
  have hv : ∑ i, v i = S := by
    apply sub_eq_zero.mp
    unfold S
    rw [← sum_sub_distrib, ← hs]
    apply sum_congr rfl
    intro i _
    unfold v w
    rcases le_total (u i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  have hj : ∑ i, f (v i) ≤ m * f (S / m) := by
    let t := univ.erase k
    have ht : t.card = m := by simp [t]
    have hwgt : ∑ _i ∈ t, (m : ℝ)⁻¹ = 1 := by
      simp [ht, hm'.ne']
    have hj := hf.le_map_sum (w := fun _ => (m : ℝ)⁻¹) (fun _ _ => (inv_pos.mpr hm').le) hwgt
      (p := v) (fun i _ => Set.mem_Ici.mpr (le_max_right _ _))
    simp only [smul_eq_mul, ← mul_sum] at hj
    have hv' : ∑ i ∈ t, v i = S := by
      simpa only [t, hvk, add_zero] using (sum_erase_add univ v (mem_univ k)).trans hv
    have hf' : ∑ i ∈ t, f (v i) = ∑ i, f (v i) :=
      by simpa only [t, hvk, hf0, add_zero] using sum_erase_add univ (fun i => f (v i)) (mem_univ k)
    rw [hf', hv', ← div_eq_inv_mul, ← div_eq_inv_mul] at hj
    exact (div_le_iff₀' hm').mp hj
  have hspl : ∑ i, (w i / S * (m * f (S / m)) + f (-w i)) < 0 := by
    have hstrict (i) (hi : 0 < w i) :=
      split_weight hm' hS hi (hiS i) f hf hf0 hp
    refine sum_neg' (fun i _ => ?_) ⟨k, mem_univ _, hstrict k hwk⟩
    rcases (hw i).eq_or_lt with h | h
    · simp [← h, hf0]
    · exact (hstrict i h).le
  rw [sum_add_distrib, ← sum_mul, ← sum_div, show (∑ i, w i) = S from rfl,
    div_self hS.ne', one_mul] at hspl
  have hu (i) : f (u i) = f (v i) + f (-w i) := by
    unfold v w
    rcases le_total (u i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), hf0, zero_add, neg_neg]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), neg_zero, hf0, add_zero]
  simp_rw [hu]
  rw [sum_add_distrib]
  exact lt_of_le_of_lt (add_le_add hj le_rfl) hspl

end KKT
