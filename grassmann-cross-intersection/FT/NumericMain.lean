module

public import FT.NumericBall

@[expose] public section

/-! Scalar inputs to the equal and mixed projection branches. -/

noncomputable section
namespace FT.Numeric
open Real Finset

private lemma m_bound {H m : ℕ} (hm : 2 ≤ m) (hH : 2*m ≤ H+3) :
    m ≤ 2*((2:ℝ)^H - 1) := by
  have hh : 1 ≤ H := by omega
  have hh' : (H : ℝ) + 1 ≤ (2:ℝ)^H := by
    clear hm hH hh
    induction H with
    | zero => norm_num
    | succ H ih => rw [pow_succ, Nat.cast_succ]; linarith
  have hh1 : (1 : ℝ) ≤ H := by exact_mod_cast hh
  have hh2 : (2:ℝ)*m ≤ H+3 := by exact_mod_cast hH
  linarith

/-- At equal shadow densities the first-layer coefficient already gives
the exact projection baseline, even for `n = 2*d+1`. -/
theorem equal_params {q : ℝ} {n d m : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d) (hm : 2 ≤ m)
    (hn : m*d < n) :
    let s := density q n d
    let L := baseline q n d d
    (0 < s ∧ s < 1) ∧ (0 < L ∧ L < 1) ∧ coeff s L < 1 ∧
      (m : ℝ) * coeff s L ≤ 2 ∧ s*L/(1-s) = odds q n d ∧
      s*(1-L) = density q (n-d) d := by
  intro s L
  have hn' : d+d < n := by nlinarith
  have he : n = d+d+(n-2*d) := by omega
  have hs : 0 < s := density_pos hq (by omega)
  have hs' : s < 1 := (density_half hq (by omega) (by omega)).trans_lt (by norm_num)
  have hl : 0 < L := baseline_pos hq (by omega) (by omega) (by omega) he
  have hl' : L < 1 := baseline_lt hq hn'
  have hw := baseline_rel hq (by omega) (by omega) (by omega) he
  have hh : 2*m ≤ n-2*d+3 := by
    have ht : 2*d + (m-2)*2 ≤ m*d := by
      have he' : 2*d + (m-2)*d = m*d := by rw [← add_mul, Nat.add_sub_of_le hm]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _).trans_eq he'
    omega
  have hm' : (m : ℝ) ≤ 2*(q^(n-2*d)-1) := by
    linarith only [m_bound hm hh, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hq (n-2*d)]
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp := mul_pos (sub_pos.mpr hs') (sub_pos.mpr hl')
  have he1 : (m:ℝ) * coeff s L < 2 := by
    rw [coeff, ← mul_div_assoc, div_lt_iff₀ hp]
    change L * _ < (1-L)*(1-s) at hw
    linarith only [hw, mul_le_mul_of_nonneg_right hm' hl.le]
  have h0 : 0 < coeff s L := div_pos hl hp
  refine ⟨⟨hs,hs'⟩,⟨hl,hl'⟩,by nlinarith,he1.le,?_,baseline_mul hq (by omega)⟩
  have hs2 : L^2*(s*s) = (odds q n d*odds q n d)*(1-s)*(1-s) :=
    baseline_sq hq (by omega) (by omega) (by omega) he
  have ho := odds_pos hq (by omega : 1 ≤ d) (by omega : d < n)
  rw [div_eq_iff (sub_pos.mpr hs').ne']
  exact (sq_eq_sq₀ (mul_pos hs hl).le (mul_pos ho (sub_pos.mpr hs')).le).mp (by linarith only [hs2])

variable {ι : Type*}

/-- With pivot ratio `1/y < 1`, the ball coefficients meet the hypotheses
of the conditional moment estimate. Its product lower bound strictly
exceeds the product of the projected star densities. -/
theorem mixed_params (I : Finset ι) (b : ι → ℕ) (x : ι → ℝ) {q y : ℝ} {n d : ℕ}
    (hq : q = 2 ∨ 3 ≤ q) (hd : 2 ≤ d) (hm : 2 ≤ I.card) (hn : I.card*d < n)
    (hy : 1 < y) (hprod : y ≤ ∏ i ∈ I, x i) (hex : ∃ i ∈ I, 1 < x i)
    (hb : ∀ i ∈ I, d ≤ b i) (hh : ∀ i ∈ I, d+b i+2 ≤ n)
    (hmin : ∀ i ∈ I, 1/y ≤ x i)
    (hdens : ∀ i ∈ I, density q n (b i)*x i ≤ 1)
    (hpair : ∀ i ∈ I, y/x i ≤ qnum q (n-d-b i))
    (hlow : ∀ i ∈ I, x i ≤ 1 → b i = d)
    (hp : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → b i + b j < n) :
    let s := density q n d / y
    let δ := fun i => density q n (b i)*x i
    let L := fun i => loss q n d (b i) s (δ i)
    (0 < s ∧ s < 1) ∧ (∀ i ∈ I, 0 < δ i) ∧
      (∀ i ∈ I, 0 ≤ L i ∧ L i < 1) ∧ (∀ i ∈ I, coeff s (L i) < 1) ∧
      (∑ i ∈ I, coeff s (L i)) ≤ 2 ∧
      (∀ i ∈ I, (δ i*L i)^2*s/(1-s) = lambdaSq q n d (b i)*(δ i*(1-δ i))) ∧
      (∏ i ∈ I, density q (n-d) (b i)) < ∏ i ∈ I, δ i*(1-L i) := by
  intro s δ L
  let H := n - 2*d
  let h := fun i => n-d-b i
  let l := fun i => baseline q n d (b i)
  let u := density q n d
  let v := fun i => density q n (b i)
  have hn' : d+d < n := by nlinarith
  have hq2 : 2 ≤ q := by rcases hq with hq|hq <;> linarith
  have hu : 0 < u := density_pos hq2 (by omega)
  have hu' : u ≤ 1/2 := density_half hq2 (by omega) (by omega)
  have hy' : 0 < y := by linarith
  have hs : 0 < s ∧ s < 1 := ⟨div_pos hu hy', (div_lt_one hy').mpr (by linarith)⟩
  have hp' (i) (hi : i ∈ I) (j) (hj : j ∈ I) (hne : i ≠ j) : H < h i + h j := by
    unfold H h
    have := hp i hi j hj hne
    omega
  have hH : 2 ≤ H := by
    obtain ⟨i,hi,_⟩ := hex
    have := hh i hi
    have := hb i hi
    unfold H
    omega
  have hm' : 2*I.card ≤ H+3 := by
    have ht : 2*d + (I.card-2)*2 ≤ I.card*d := by
      have he' : 2*d + (I.card-2)*d = I.card*d := by rw [← add_mul, Nat.add_sub_of_le hm]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _).trans_eq he'
    unfold H
    omega
  have he (i) (hi : i ∈ I) : n = d+b i+h i := by
    have := hh i hi
    unfold h
    omega
  have hb1 (i) (hi : i ∈ I) : 1 ≤ b i := by have := hb i hi; omega
  have hb2 (i) (hi : i ∈ I) : 2 ≤ h i := by have := hh i hi; unfold h; omega
  have hb3 (i) (hi : i ∈ I) : d+b i < n := by have := hh i hi; omega
  have hv (i) (hi : i ∈ I) : 0 < v i := density_pos hq2 (by have := hh i hi; omega)
  have hδ (i) (hi : i ∈ I) : 0 < δ i :=
    mul_pos (hv i hi) ((one_div_pos.mpr hy').trans_le (hmin i hi))
  have hslot (i) (hi : i ∈ I) : Slot q u y H (h i) (x i) (v i) (L i) (l i) := by
    have h1 := hb1 i hi
    have h2 : 1 ≤ h i := (by have := hb2 i hi; omega)
    have hv' : v i < 1 := (density_half hq2 h1 (by have := hh i hi; omega)).trans_lt (by norm_num)
    refine ⟨hb2 i hi, hv i hi, hv', hmin i hi, hdens i hi, hpair i hi, ?_, sqrt_nonneg _,
      (baseline_pos hq2 (by omega) h1 h2 (he i hi)).le, baseline_lt hq2 (hb3 i hi),
      (baseline_rel hq2 (by omega) h1 h2 (he i hi)).le, ?_⟩
    · intro hx
      unfold v h H
      rw [hlow i hi hx]
      exact ⟨rfl, by omega⟩
    · have hsq : l i ^ 2 * (u*v i) = lambdaSq q n d (b i) * (1-u)*(1-v i) :=
        baseline_sq hq2 (by omega) h1 h2 (he i hi)
      have hL : L i ^ 2 = lambdaSq q n d (b i) * (1-s) * (1-δ i) / (s*δ i) :=
        loss_sq hq2 (by omega) h1 (hb3 i hi) hs ⟨hδ i hi, hdens i hi⟩
      have hvi := hv i hi
      have hxi := (one_div_pos.mpr hy').trans_le (hmin i hi)
      change L i^2*(1-u)*(1-v i) = _
      rw [hL]
      change lambdaSq q n d (b i) * (1-u/y) * (1-v i*x i) / (u/y*(v i*x i)) *
        (1-u)*(1-v i) = _
      field_simp
      linarith only [congrArg (· * ((y-u)*(1-v i*x i))) hsq]
  have hsq (i) (hi : i ∈ I) : (L i/(1-s))^2 ≤ (q^h i-1)/(q^h i)^2 := by
    apply (hslot i hi).sq_coeff hq2 hu hu' hy
    have ht := strong_lambda hq2 (by omega) (hb1 i hi) (hb2 i hi) (he i hi)
    have hw : l i^2*(u*v i) = lambdaSq q n d (b i)*(1-u)*(1-v i) :=
      baseline_sq hq2 (by omega) (hb1 i hi) (by have := hb2 i hi; omega) (he i hi)
    change lambdaSq q n d (b i)*(q^h i)^2 ≤ (1-u/2)*u*v i at ht
    apply le_of_mul_le_mul_right _ (mul_pos hu (hv i hi))
    linarith only [congrArg (· * (q^h i)^2) hw, mul_le_mul_of_nonneg_right ht
      (mul_nonneg (show 0 ≤ 1-u by linarith) (sub_nonneg.mpr (hslot i hi).lt.le))]
  have hg (i) (hi : i ∈ I) :=
    coeff_global hq2 hs (hslot i hi).Lnn (hb2 i hi) (hsq i hi)
  refine ⟨hs, hδ, fun i hi => ⟨(hslot i hi).Lnn, (hg i hi).1.trans (by norm_num)⟩,
    fun i hi => (hg i hi).2.1.trans_lt (by norm_num),
    coeff_sum I h (fun i => coeff s (L i)) hm' hp' (fun i hi => (hg i hi).2) ?_, ?_, ?_⟩
  · intro h3 hc3 i hi
    by_cases h3' : 3 ≤ h i
    · exact ((hg i hi).2.2 h3').trans (le_trans
        (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))
        (by norm_num))
    have h2 : h i = 2 := by have := hb2 i hi; omega
    have ht : (L i/(1-s))^2 ≤ (2/5)^2 := by
      rcases hq with hq | hq
      · have he' := he i hi
        unfold H at h3
        rw [hc3] at hn
        have hd2 : d = 2 := by omega
        have hn7 : n = 7 := by omega
        have hb3' : b i = 3 := by omega
        have hw : l i^2 ≤ 4/75*(1-u/(q^h i-1))*(1-u)*(1-v i) := by
          norm_num [l, u, v, hq, hd2, hn7, h2, hb3', baseline, density, qnum]
        apply (sq_pivot (hslot i hi) hq2 hu hu' hy (by norm_num) hw).trans
        norm_num [hq, h2]
      · apply (hsq i hi).trans
        rw [h2]
        apply (sq_mono (by norm_num : (2:ℝ) ≤ 3^2) (pow_le_pow_left₀ (by norm_num) hq 2)).trans
        norm_num
    exact (coeff_bound hs (hslot i hi).Lnn (by norm_num : (0:ℝ) < 2/5) (by norm_num)
      (le_of_sq_le_sq ht (by norm_num))).2.trans (by norm_num)
  · intro i hi
    exact (loss_var hq2 (by omega) (hb1 i hi) (hb3 i hi) hs
      ⟨hδ i hi, hdens i hi⟩).trans (mul_assoc _ _ _)
  · have ht := finalComparison I h x v L l hq2 hu (by linarith) hy hH hm' hp' hex hslot
    let r := fun i => (1-L i)/(1-l i)
    have hpos : 0 < ∏ i ∈ I, r i := prod_pos (fun i hi =>
      div_pos (by linarith [(hg i hi).1]) (sub_pos.mpr (hslot i hi).llt))
    have ht' : 1 < (∏ i ∈ I, x i) * ∏ i ∈ I, r i :=
      ht.trans_le (mul_le_mul_of_nonneg_right hprod hpos.le)
    have hB (i) (hi : i ∈ I) : 0 < density q (n-d) (b i) :=
      density_pos hq2 (by have := hh i hi; omega)
    apply lt_of_lt_of_eq (lt_mul_of_one_lt_right (prod_pos hB) ht')
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have he' : v i*(1-l i) = density q (n-d) (b i) :=
      baseline_mul hq2 (by have := hh i hi; omega)
    rw [← he']
    change v i * (1-l i) * (x i * ((1-L i)/(1-l i))) = (v i*x i)*(1-L i)
    have := sub_pos.mpr (hslot i hi).llt
    field_simp

end FT.Numeric
