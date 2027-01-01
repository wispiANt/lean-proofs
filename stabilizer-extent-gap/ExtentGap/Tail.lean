module
public import ExtentGap.Transfer
public import ExtentGap.Flat

noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap
variable {n k : ℕ}

def uniformFlat (e : Bits k → Bits n) (x : Bits n) : ℂ :=
  if x ∈ Set.range e then (scale k : ℂ) else 0

theorem uniform_stab {e : Bits k → Bits n} (he : Affine add e) :
    Stabilizer add (uniformFlat e) := by
  refine ⟨k,e,fun _ => false,fun _ => false,he,fun _ _ => rfl,
    fun _ _ _ _ => rfl,?_,?_⟩
  · intro x
    simp [uniformFlat, phase, sign]
  · intro x hx
    simp [uniformFlat, hx]

theorem flat_sum {y : Bits n → ℂ} (hy : feasible add y) {e : Bits k → Bits n}
    (he : Affine add e) : ‖∑ i, y (e i)‖ ≤ Real.sqrt (2^k) := by
  have h := hy _ (uniform_stab he)
  have hh : pairing y (uniformFlat e) = star (∑ i, y (e i)) * scale k := by
    symm
    rw [star_sum, sum_mul]
    apply Fintype.sum_of_injective e (fun _ _ => he.1 _ _)
    · intro x hx
      simp [uniformFlat, hx]
    · intro i
      simp [uniformFlat]
  rw [hh, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, scale,
    abs_of_pos (by positivity), ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul] at h
  exact h

def level (a : Bits n → ℝ) (j : ℕ) :=
  univ.filter fun x => 2 * ((j : ℝ)+2) < n * (a x)^2 ∧ 0 < a x

theorem tail (a : Bits n → ℝ) (ha : ∀ x, a x ≤ 1)
    (hf : ∀ k (e : Bits k → Bits n), Affine add e → ∑ i, a (e i) ≤ Real.sqrt (2^k))
    (j : ℕ) : (level a j).card * 2^j ≤ 2 * 2^n := by
  by_contra! h
  have hne : (level a j).Nonempty :=
    card_pos.mp (Nat.pos_of_mul_pos_right (lt_trans (by positivity) h))
  obtain ⟨x,hx⟩ := hne
  obtain ⟨hx1,hx2⟩ := (mem_filter.mp hx).2
  have hnj : j+2 ≤ n := by
    have hx3 : (a x)^2 ≤ 1 := by nlinarith [ha x]
    have hh : (j:ℝ)+2 ≤ n := by nlinarith [mul_le_mul_of_nonneg_left hx3 (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    exact_mod_cast hh
  let k := Nat.log 2 (n / (j+2))
  have hk : (j+2) * 2^k ≤ n := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < j+2)).mp
      (Nat.pow_log_le_self _ (Nat.ne_of_gt (Nat.div_pos hnj (by omega))))
  have hk' : n < 2^k * (2*(j+2)) := by
    rw [← mul_assoc, ← pow_succ]
    exact Nat.lt_mul_of_div_lt (Nat.lt_pow_succ_log_self (by decide) _) (by omega)
  obtain ⟨e,he,hA⟩ := dense_flat _ j k h hk
  have hd : (n : ℝ) < 2^k * (2*((j:ℝ)+2)) := by exact_mod_cast hk'
  have hh (i : Bits k) : Real.sqrt (2^k) < 2^k * a (e i) := by
    obtain ⟨h1,h2⟩ := (mem_filter.mp (hA i)).2
    have h3 : 1 < (2:ℝ)^k * (a (e i))^2 := by
      apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2*((j:ℝ)+2))
      nlinarith [mul_lt_mul_of_pos_right hd (sq_pos_of_pos h2)]
    apply Real.sqrt_lt' (by positivity) |>.mpr
    rw [mul_pow, sq (2^k : ℝ), mul_assoc]
    exact lt_mul_of_one_lt_right (by positivity) h3
  have hs := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hh i)
  rw [← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hs
  simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at hs
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (hf k e he) (by positivity : (0:ℝ) ≤ 2^k))) hs

theorem layer_sum (a : Bits n → ℝ) (ha : ∀ x, a x ≤ 1) (x : Bits n) :
    (n : ℝ) * (max (a x) 0)^2 ≤
      4 + 2 * ∑ j ∈ range n, if x ∈ level a j then (1:ℝ) else 0 := by
  have aux (m : ℕ) : min ((n : ℝ) * (max (a x) 0)^2) (2*((m:ℝ)+2)) ≤
      4 + 2 * ∑ j ∈ range m, if x ∈ level a j then (1:ℝ) else 0 := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [sum_range_succ, Nat.cast_succ]
      by_cases hx : x ∈ level a m
      · rw [ite_eq_left hx]
        obtain ⟨h1,h2⟩ := (mem_filter.mp hx).2
        rw [max_eq_left h2.le, min_eq_right h1.le] at ih
        exact (min_le_right _ _).trans (by linarith)
      · rw [ite_eq_right hx, add_zero]
        have he : (n:ℝ) * (max (a x) 0)^2 ≤ 2*((m:ℝ)+2) := by
          by_cases hp : 0 < a x
          · rw [max_eq_left hp.le]
            exact le_of_not_gt fun h => hx (mem_filter.mpr ⟨mem_univ _,h,hp⟩)
          · rw [max_eq_right (le_of_not_gt hp), zero_pow (by decide), mul_zero]
            positivity
        rw [min_eq_left he] at ih
        exact (min_le_left _ _).trans ih
  have h : (max (a x) 0)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (le_max_right (a x) 0) (max_le (ha x) zero_le_one) 2
  have ht := aux n
  rw [min_eq_left (by nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n : (0:ℝ) ≤ n)])] at ht
  exact ht

theorem component_mass (a : Bits n → ℝ) (ha : ∀ x, a x ≤ 1)
    (hf : ∀ k (e : Bits k → Bits n), Affine add e → ∑ i, a (e i) ≤ Real.sqrt (2^k)) :
    (n:ℝ) * ∑ x, (max (a x) 0)^2 ≤ 12 * 2^n := by
  have hg : ∑ j ∈ range n, ((level a j).card : ℝ) ≤ 4 * 2^n := by
    calc
      _ ≤ ∑ j ∈ range n, (2 * 2^n) * ((2:ℝ)⁻¹)^j := by
        apply sum_le_sum
        intro j _
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact_mod_cast tail a ha hf j
      _ ≤ _ := by
        rw [← mul_sum, geom_sum_eq (by norm_num)]
        have hp : (0:ℝ) ≤ (2⁻¹:ℝ)^n := by positivity
        have hu : ((2⁻¹:ℝ)^n-1)/(2⁻¹-1) ≤ 2 := by
          rw [div_le_iff_of_neg (by norm_num : (2⁻¹:ℝ)-1 < 0)]
          linarith
        nlinarith [mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 2 * 2^n)]
  rw [mul_sum]
  apply (sum_le_sum (fun x _ => layer_sum a ha x)).trans
  rw [sum_add_distrib, ← mul_sum, sum_comm (s := univ) (t := range n)]
  simp [Bits] at *
  linarith

theorem rotated_mass {y : Bits n → ℂ} (hy : feasible add y) {c : ℂ} (hc : ‖c‖ = 1) :
    (n:ℝ) * ∑ x, (max (c * y x).re 0)^2 ≤ 12 * 2^n := by
  apply component_mass
  · intro x
    apply (Complex.re_le_norm _).trans
    rw [norm_mul, hc, one_mul]
    exact feasible_coord bits_op hy x
  · intro k e he
    rw [← Complex.re_sum, ← mul_sum]
    apply (Complex.re_le_norm _).trans
    rw [norm_mul, hc, one_mul]
    exact flat_sum hy he

theorem dual_mass {y : Bits n → ℂ} (hy : feasible add y) :
    (n:ℝ) * ∑ x, ‖y x‖^2 ≤ 48 * 2^n := by
  have h (z : ℂ) : ‖z‖^2 =
      (max z.re 0)^2 + (max (-z.re) 0)^2 + (max z.im 0)^2 + (max (-z.im) 0)^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hh (a : ℝ) : a * a = (max a 0)^2 + (max (-a) 0)^2 := by
      rcases le_total a 0 with ha|ha
      · simp [max_eq_right ha, max_eq_left (neg_nonneg.mpr ha), sq]
      · simp [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha), sq]
    rw [hh z.re, hh z.im, add_assoc _ ((max z.im 0)^2)]
  have h1 := rotated_mass hy (c := 1) (by simp)
  have h2 := rotated_mass hy (c := -1) (by simp)
  have h3 := rotated_mass hy (c := -Complex.I) (by simp)
  have h4 := rotated_mass hy (c := Complex.I) (by simp)
  simp at h1 h2 h3 h4
  simp only [h, sum_add_distrib, mul_add]
  linarith

end ExtentGap
