module

public import Dow.Period

@[expose] public section

/-! A Fourier moment argument via inversion against the support indicator. -/
open Finset AddChar ZMod
open scoped Pointwise ComplexConjugate
namespace Dow

variable {p : ℕ} [NeZero p]
noncomputable def spectrumSum (V : Finset (ZMod p)) (k : ZMod p) : ℂ :=
  ∑ x ∈ V, stdAddChar (x*k)

private theorem fourier_cover (V W : Finset (ZMod p)) (j : ℕ)
    (b : ZMod p) (h : ∀ x ∈ j • V, b + x ∈ W) :
    ∑ k, stdAddChar (b*k) * spectrumSum V k ^ j * conj (spectrumSum W k) =
      (p : ℂ) * (V.card : ℂ) ^ j := by
  induction j generalizing b with
  | zero =>
    have hb := h 0 (by simp)
    rw [add_zero] at hb
    simp only [pow_zero, mul_one, spectrumSum, map_sum, ← map_neg_eq_conj,
      mul_sum, ← map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul]
    rw [sum_comm]
    have aux (u : ZMod p) : ∑ i, stdAddChar (u * i) = if u = 0 then (p : ℂ) else 0 := by
      split_ifs with hu
      · simp [hu, map_zero_eq_one, ZMod.card]
      · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar p hu)
    simp [aux, sub_eq_zero, hb]
  | succ j ih =>
    have hi (t) (ht : t ∈ V) := ih (b+t) (by
      intro x hx
      rw [add_assoc]
      apply h
      rw [succ_nsmul, add_comm]
      exact mem_add.mpr ⟨t,ht,x,hx,rfl⟩)
    have he (k : ZMod p) :
        stdAddChar (b*k) * spectrumSum V k ^ (j+1) * conj (spectrumSum W k) =
        ∑ t ∈ V, stdAddChar ((b+t)*k) * spectrumSum V k ^ j * conj (spectrumSum W k) := by
      simp_rw [add_mul, map_add_eq_mul, ← sum_mul, ← mul_sum]
      rw [pow_succ']
      unfold spectrumSum
      ring
    simp_rw [he]
    rw [sum_comm, sum_congr rfl hi, sum_const, nsmul_eq_mul, pow_succ]
    ring

theorem spectrum_parseval (V : Finset (ZMod p)) :
    ∑ k, ‖spectrumSum V k‖ ^ 2 = (p : ℝ) * V.card := by
  have h := fourier_cover V V 1 0 (by simp)
  apply Complex.ofReal_injective
  simp only [zero_mul, map_zero_eq_one, one_mul, pow_one, Complex.mul_conj] at h
  simpa only [Complex.ofReal_sum, Complex.sq_norm, Complex.ofReal_mul,
    Complex.ofReal_natCast] using h

theorem spectrum_moment (V : Finset (ZMod p)) (j : ℕ) :
    (p : ℝ) * ((V.card : ℝ)^2)^j ≤
      (∑ k, (‖spectrumSum V k‖ ^ 2)^j) * (j • V).card := by
  let W := j • V
  have h := fourier_cover V W j 0 (by simp [W])
  simp only [zero_mul, map_zero_eq_one, one_mul] at h
  have hb : (p : ℝ) * (V.card : ℝ)^j ≤
      ∑ k, ‖spectrumSum V k‖^j * ‖spectrumSum W k‖ := by
    have hh := norm_sum_le univ (fun k => spectrumSum V k ^ j * conj (spectrumSum W k))
    rw [h] at hh
    simpa [norm_mul, norm_pow] using hh
  have hc := sum_mul_sq_le_sq_mul_sq univ
    (fun k => ‖spectrumSum V k‖^j) (fun k => ‖spectrumSum W k‖)
  rw [spectrum_parseval] at hc
  have he := (pow_le_pow_left₀ (by positivity) hb 2).trans hc
  simp_rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul] at he
  apply le_of_mul_le_mul_left _ (show 0 < (p : ℝ) by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p))
  unfold W at he
  convert he using 1 <;> ring

@[simp] theorem spectrum_zero (V : Finset (ZMod p)) :
    spectrumSum V 0 = V.card := by simp [spectrumSum, map_zero_eq_one]

/-- A support estimate gives a large nontrivial Fourier coefficient. -/
theorem exists_large_spectrum (V : Finset (ZMod p)) (hv : V.Nonempty) (j : ℕ)
    (u : ℝ) (hu : 0 ≤ u)
    (h : (((j+1) • V).card : ℝ) * (V.card + u^j * p) < (p : ℝ) * V.card) :
    ∃ k : ZMod p, k ≠ 0 ∧ u * (V.card : ℝ)^2 < ‖spectrumSum V k‖^2 := by
  by_contra! hn
  let v : ℝ := V.card
  let f := fun k => ‖spectrumSum V k‖^2
  have hb : ∑ k, f k ^ (j+1) ≤ (v^2)^(j+1) + (u*v^2)^j * (p*v) := by
    have he : ∑ k, f k = p*v := spectrum_parseval V
    rw [← he, mul_sum]
    have h0 : f 0 = v^2 := by simp [f,v]
    rw [← h0, ← add_sum_erase _ _ (mem_univ 0)]
    apply add_le_add_right
    have hh : ∑ k ∈ univ.erase 0, f k ^ (j+1) ≤
        ∑ k ∈ univ.erase 0, (u * f 0)^j * f k := by
      apply sum_le_sum
      intro k hk
      rw [pow_succ, h0]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _)
        (hn k (mem_erase.mp hk).1) _) (sq_nonneg _)
    exact hh.trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by
      intro k _ _
      unfold f
      positivity))
  have hc := (spectrum_moment V (j+1)).trans (mul_le_mul_of_nonneg_right hb (by positivity))
  have vp : 0 < v := by unfold v; exact_mod_cast card_pos.mpr hv
  have ht := mul_lt_mul_of_pos_right h (show 0 < v * (v^2)^j by positivity)
  change (((j+1) • V).card : ℝ) * (v + u^j * p) * _ < p * v * _ at ht
  change (p : ℝ) * (v^2)^(j+1) ≤ _ at hc
  rw [pow_succ, mul_pow u] at hc
  exact (not_le_of_gt ht) (by convert hc using 1 <;> ring)

open Real in
private lemma char_bound (t : ZMod p) (ht : 2*t.val ≤ p) :
    8 * ((t.val : ℝ) / p)^2 ≤ 1 - (stdAddChar t).re := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  let α := 2 * π * ((t.val : ℝ) / p)
  have ha : |α| ≤ π := by
    unfold α
    rw [abs_of_nonneg (by positivity)]
    have hb : (t.val : ℝ) / p ≤ 1/2 := by
      rw [div_le_iff₀ hp]
      linarith [show 2 * (t.val : ℝ) ≤ p by exact_mod_cast ht]
    nlinarith [pi_pos]
  have he : stdAddChar t = Complex.exp (α * Complex.I) := by
    rw [stdAddChar_apply, toCircle_apply]
    unfold α
    push_cast
    congr 1
    ring
  rw [he, Complex.exp_ofReal_mul_I_re]
  have h := Real.cos_le_one_sub_mul_cos_sq ha
  have heq : 2 / π^2 * α^2 = 8 * ((t.val : ℝ) / p)^2 := by
    unfold α
    field_simp
    ring
  linarith

theorem char_dist (t : ZMod p) :
    8 * (((min t.val (-t).val : ℕ) : ℝ) / p)^2 ≤ 1 - (stdAddChar t).re := by
  by_cases ht : t = 0
  · simp [ht, map_zero_eq_one]
  have : NeZero t := ⟨ht⟩
  have hn := ZMod.val_neg_of_ne_zero t
  have hb := t.val_lt
  by_cases hs : 2*t.val ≤ p
  · rw [min_eq_left (by omega)]
    exact char_bound t hs
  · rw [min_eq_right (by omega)]
    simpa [map_neg_eq_conj] using char_bound (-t) (by omega)

theorem spectrum_defect (V : Finset (ZMod p)) (k : ZMod p) :
    ∑ b ∈ V, ∑ a ∈ V, (1 - (stdAddChar ((a-b)*k)).re) =
      (V.card : ℝ)^2 - ‖spectrumSum V k‖^2 := by
  simp_rw [sum_sub_distrib, ← Complex.re_sum, sub_mul, sub_eq_add_neg, map_add_eq_mul,
    map_neg_eq_conj, ← sum_mul, ← mul_sum, ← map_sum]
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  simp [spectrumSum, sq]

def cycDist (x : ZMod p) := min x.val (-x).val

theorem spectrum_concentration (V : Finset (ZMod p)) (k : ZMod p)
    (d q : ℕ) (hd : 0 < d) (hq : 0 < q)
    (hk : (1 - 8 / (d : ℝ)^2 / q) * (V.card : ℝ)^2 < ‖spectrumSum V k‖ ^ 2) :
    ∃ b ∈ V, ∃ W ⊆ V,
      (q-1)*V.card < q*W.card ∧ ∀ a ∈ W, d * cycDist ((a-b)*k) < p := by
  let w (b : ZMod p) := V.filter fun a => d * cycDist ((a-b)*k) < p
  let c : ℝ := 8 / (d : ℝ)^2
  have hc : 0 < c := by unfold c; positivity
  have hb (b : ZMod p) : (V.card : ℝ) * c - (w b).card * c ≤
      ∑ a ∈ V, (1 - (stdAddChar ((a-b)*k)).re) := by
    let A := V.filter fun a => ¬ d * cycDist ((a-b)*k) < p
    have hs : (w b).card + A.card = V.card := card_filter_add_card_filter_not _
    rw [← hs, Nat.cast_add, add_mul, add_sub_cancel_left]
    calc
      _ = ∑ _a ∈ A, c := by simp
      _ ≤ ∑ a ∈ A, (1 - (stdAddChar ((a-b)*k)).re) := by
        apply sum_le_sum
        intro a ha
        have hp : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
        have h : 1 / (d : ℝ) ≤ (cycDist ((a-b)*k) : ℝ) / p := by
          rw [div_le_div_iff₀ (by positivity) hp, one_mul, mul_comm]
          exact_mod_cast le_of_not_gt (mem_filter.mp ha).2
        apply le_trans _ (char_dist _)
        simpa only [c, div_pow, one_pow, ← mul_div_assoc, mul_one, cycDist] using
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) (by norm_num : (0:ℝ) ≤ 8)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ =>
        le_trans (by positivity) (char_dist _))
  by_contra! he
  have hh (b) (hb' : b ∈ V) : (V.card : ℝ) * c / q ≤
      ∑ a ∈ V, (1 - (stdAddChar ((a-b)*k)).re) := by
    refine le_trans ?_ (hb b)
    have ht : q*(w b).card ≤ (q-1)*V.card := by
      by_contra! hf
      obtain ⟨a,ha,hg⟩ := he b hb' _ (filter_subset _ _) hf
      exact not_lt_of_ge hg (mem_filter.mp ha).2
    have ht' : (q:ℝ)*(w b).card ≤ (q-1:ℝ)*V.card := by
      have hr := Nat.cast_le (α := ℝ) |>.mpr ht
      push_cast [Nat.cast_sub hq] at hr
      exact hr
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right ht' hc.le]
  have h := sum_le_sum hh
  rw [sum_const, nsmul_eq_mul, spectrum_defect] at h
  unfold c at h
  simp only [div_eq_mul_inv] at h hk
  linarith

end Dow
