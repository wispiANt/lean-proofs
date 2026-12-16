module

public import Width.Cost

@[expose] public section

/-! Two half-rank families. Compare symmetric perturbations factor by
factor in the Gaussian product, then use the cross-odds bound. -/
noncomputable section
open Real Finset FT
namespace Width
variable {z t u q Z Q : ℝ} {d n : ℕ}

private lemma pair_sum (f g : ℕ → ℝ) (hz : 1 < z)
    (hf : ∀ i < d, z ≤ f i) (hg : ∀ i < d, 0 ≤ g i ∧ g i ≤ 1/z)
    (hp : ∀ i < d, z + 1/z ≤ f i + g i) :
    z^d ≤ ∏ i ∈ range d, f i ∧
    z^d + (1/z)^d ≤ (∏ i ∈ range d, f i) + ∏ i ∈ range d, g i := by
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨h1,h2⟩ := ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega))
      (fun i hi => hp i (by omega))
    have hz' : 0 < z := by linarith
    have hz1 : 1/z ≤ 1 := (div_le_one hz').mpr hz.le
    have h3 : ∏ i ∈ range d, g i ≤ 1 := prod_le_one₀ (fun i hi =>
      (hg i (Nat.lt_succ_of_lt (mem_range.mp hi))).1) (fun i hi =>
        (hg i (Nat.lt_succ_of_lt (mem_range.mp hi))).2.trans hz1)
    have h4 : ∏ i ∈ range d, g i ≤ ∏ i ∈ range d, f i :=
      h3.trans ((one_le_pow₀ hz.le).trans h1)
    rw [pow_succ,pow_succ,prod_range_succ,prod_range_succ]
    refine ⟨mul_le_mul h1 (hf d (by omega)) hz'.le ((pow_pos hz' d).le.trans h1),?_⟩
    have h5 := prod_nonneg (s := range d) (f := g) fun i hi =>
      (hg i (Nat.lt_succ_of_lt (mem_range.mp hi))).1
    linarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1/z by positivity),
      mul_le_mul_of_nonneg_right h1 (show 0 ≤ z-1/z by linarith),
      mul_le_mul_of_nonneg_left (hp d (by omega)) h5,
      mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr (hf d (by omega)))]

private lemma pair_power (hz : 1 < z) (hd : 2 ≤ d) :
    2 + 4*(z+1/z-2) ≤ z^d + (1/z)^d := by
  have hz' : 0 < z := by linarith
  have he : z*(1/z) = 1 := mul_one_div_cancel hz'.ne'
  induction d, hd using Nat.le_induction with
  | base => nlinarith [sq_nonneg (z+1/z-2)]
  | succ d hd ih =>
    have h : 1/z ≤ 1 := (div_le_one hz').mpr hz.le
    have hh : 1/z ≤ z := by linarith
    rw [pow_succ,pow_succ]
    linarith only [ih,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh d)
      (sub_nonneg.mpr hz.le),mul_nonneg (show 0 ≤ (1/z)^d by positivity)
        (show 0 ≤ z+1/z-2 by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hz.ne')])]

private lemma pair_factors (hq : 2 ≤ q) (hd : 2 ≤ d) (hz : 1 < z) (hz' : z ≤ q)
    (hZ : Z = q^(d+d-1)) (hQ : Q = q^d) :
    let f := fun i : ℕ => (Z*z-q^i)/(Z-q^i)
    let g := fun i : ℕ => (Z*(1/z)-q^i)/(Z-q^i)
    Q+1 < (Q-1)*((∏ i ∈ range d, f i)*(∏ i ∈ range d, g i)) +
      (∏ i ∈ range d, f i) + ∏ i ∈ range d, g i := by
  intro f g
  have pq : 0 < q := by linarith
  have pz : 0 < z := by linarith
  have pZ : 0 < Z := by rw [hZ]; positivity
  have hq1 : 1 < q := by linarith
  have hQ1 : 1 < Q := by rw [hQ]; exact one_lt_pow₀ hq1 (by omega)
  have pQ : 0 < Q := by linarith
  have hQ' := sub_pos.mpr hQ1
  have e : Z*q = Q^2 := by rw [hZ,hQ,← pow_succ,Nat.sub_add_cancel (by omega),pow_add,sq]
  have qi i (hi : i < d) : q^i*Q ≤ Z := by
    rw [hQ,hZ,← pow_add]; exact pow_le_pow_right₀ hq1.le (by omega)
  have hden i (hi : i < d) : 0 < Z-q^i := by
    nlinarith [qi i hi,mul_pos (pow_pos pq i) hQ']
  have hf i (hi : i < d) : z ≤ f i := by
    unfold f
    rw [le_div_iff₀ (hden i hi)]
    nlinarith [mul_pos (pow_pos pq i) (sub_pos.mpr hz)]
  have hzi : 1/z ≤ 1 := (div_le_one pz).mpr hz.le
  have hg i (hi : i < d) : 0 ≤ g i ∧ g i ≤ 1/z := by
    unfold g
    constructor
    · apply div_nonneg _ (hden i hi).le
      rw [sub_nonneg,mul_one_div,le_div_iff₀ pz]
      have hqQ : q ≤ Q := by rw [hQ]; exact le_self_pow₀ hq1.le (by omega)
      exact (mul_le_mul_of_nonneg_left (hz'.trans hqQ) (pow_pos pq i).le).trans (qi i hi)
    · rw [div_le_iff₀ (hden i hi)]
      nlinarith [mul_le_mul_of_nonneg_left hzi (pow_pos pq i).le]
  let Y := z+1/z-2
  have hy : 0 < Y := by
    unfold Y; field_simp; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hz.ne')]
  have hp i (hi : i < d) : z+1/z ≤ f i + g i := by
    unfold f g
    rw [← add_div,le_div_iff₀ (hden i hi)]
    unfold Y at hy
    nlinarith [mul_pos (pow_pos pq i) hy]
  have hsum := (pair_power hz hd).trans (pair_sum f g hz hf hg hp).2
  let c := fun i : ℕ => q^i*q*Y/(Q-1)^2
  have hc i (hi : i < d) : 1-c i ≤ f i * g i := by
    have he : f i*g i = 1 - q^i*Z*Y/(Z-q^i)^2 := by
      have := hden i hi
      unfold f g Y
      field_simp
      ring
    rw [he]
    apply sub_le_sub_left
    unfold c
    rw [div_le_div_iff₀ (by have := hden i hi; positivity) (by positivity)]
    have h1 : Z*(Q-1) ≤ Q*(Z-q^i) := by linarith [qi i hi]
    have h2 := pow_le_pow_left₀ (mul_pos pZ hQ').le h1 2
    rw [mul_pow,mul_pow,← e] at h2
    apply le_of_mul_le_mul_left _ pZ
    linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ q^i*Y by positivity)]
  have hprod := prod_linear d (fun i => f i*g i) c
    (fun i hi => mul_nonneg (pz.le.trans (hf i hi)) (hg i hi).1)
    (fun i _ => by unfold c; positivity) hc
  rw [prod_mul_distrib] at hprod
  have hcost : (Q-1)*(∑ i ∈ range d, c i) ≤ 2*Y := by
    unfold c
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have h := geom_sum_mul q d
    rw [← hQ] at h
    have hs := sum_nonneg (f := fun i => q^i) (s := range d) fun i _ => (pow_pos pq i).le
    have ht : (∑ i ∈ range d, q^i)*q ≤ 2*(Q-1) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right ht (mul_pos hQ' hy).le]
  change 2+4*Y ≤ _ at hsum
  linarith only [mul_le_mul_of_nonneg_left hprod hQ'.le,hcost,hsum,hy]

lemma pair_test (hq : 2 ≤ q) (hd : 2 ≤ d) (hn : n = 2*d)
    (ht : 0 < t) (ht' : t ≤ 1) :
    let a := mass q d n (↑n-1)
    let x := mass q d n (↑n-1+t)/a
    let y := mass q d n (↑n-1-t)/a
    q^d+1 < (q^d-1)*(x*y)+x+y := by
  intro a x y
  have hq1 : 1 < q := by linarith
  have pq : 0 < q := by linarith
  have hm : ↑d ≤ (↑n:ℝ)-1 := by
    have : (d:ℝ)+1 ≤ n := by exact_mod_cast (show d+1 ≤ n by omega)
    linarith
  let Z := q^(d+d-1)
  have he : q ^ ((↑n:ℝ)-1) = Z := by
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ n),rpow_natCast,hn,two_mul]
  have h (u : ℝ) : mass q d n (↑n-1+u)/a =
      ∏ i ∈ range d, (Z*q^u-q^i)/(Z-q^i) := by
    unfold a mass
    rw [div_div_div_cancel_right₀ (pos hq1 (show (d:ℝ) ≤ n by linarith)).ne',
      ← mass,mass_prod hq1 hm,rpow_add pq,he]
  have hz := one_lt_rpow hq1 ht
  have hz' : q^t ≤ q := by simpa using rpow_le_rpow_of_exponent_le hq1.le ht'
  unfold x y
  rw [h t,sub_eq_add_neg _ t,h (-t),rpow_neg pq.le,← one_div]
  exact pair_factors hq hd hz hz' rfl rfl

end Width
