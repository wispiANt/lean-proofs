module

public import StarProof.Part.CaseCBad

@[expose] public section

open Finset
namespace Parts
open StarProofLastStretch
open Slices
variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {V U P : Finset ℕ} {D : ι → Finset ℕ → Prop}
  {u l v w a : ℕ} {f F : Finset ℕ → ℝ} {i : ι} {q τ : ℝ}

/-- the bound for one row -/
theorem row_bound (r : Rate l q) (g : Gr V (l+1) u v w) {F f G B Λ W : Finset ℕ → ℝ} {t x H M z : ℝ} (hf01 : ∀ P, f P = 0 ∨ f P = 1)
    (hfu : Inc V f) (bounds : UnitBounds F) (hFu : Inc V F) (hG01 : ∀ P, G P = 0 ∨ G P = 1)
    (hB01 : ∀ P, B P = 0 ∨ B P = 1) (hBu : Inc V (fun P => -B P)) (hΛ : ∀ P, part V u F P = Λ P + q * (Λ P - part V u f P))
    (hxd : x = avg V u f) (hxi0 : 0 ≤ x) (eF : avg V u F = H + q * (H - x)) (hH0 : 0 ≤ H)
    (hH1 : H ≤ 0.027) (hM : M = avg V u (fun P => max (Λ P) 0)) (hz0 : 0.2 ≤ z) (hbad : avg V u B ≤ 0.011)
    (hT0 : 0 ≤ t) (hT1 : t ≤ 0.225) (hW : W = fun P => (1 - f P) * (1 - B P) * (0.2 + G P + t))
    (hTm : avg V u W = z) (hTv : avg V u (fun P => W P ^ 2) ≤ (1 + 1.36 ^ 2) * z ^ 2) :
    avg V u (fun P => W P * avg (V \ P) u F) ≤
      z * (H + q * (H - x)) + q * (avg V u (fun P =>
        -(G P * part V u F P) + 1.425 * (part V u f P * part V u F P) + 1.425 * (q * (Λ P - part V u f P) ^ 2)) +
          (x + 0.011) * M + q * (x + 0.011) ^ 2 / 5.7) + 0.2269 * z * q ^ 2 := by
  have huV := uV r g; have hq := r.q0; have hq1 := r.q_small
  have g1 := gain_row (V := V) (f := f) (G := G) (B := B) (Λ := part V u F) (t := t) huV hf01 hfu hG01 hB01 hBu
    (part_inc r g hFu) (avg_part r g) hbad hT0 hT1
  have e1 : avg V u (fun P => f P * part V u F P) = avg V u (fun P => part V u f P * part V u F P) := avg_mul_part r g f F
  rw [e1, ← hxd] at g1
  have hWg : avg V u (fun P => W P * part V u F P) =
      avg V u (fun P => ((1 - f P) * (1 - B P) * (0.2 + G P + t)) * part V u F P) := by rw [hW]
  rw [← hWg] at g1
  have hy0 : 0 ≤ x + 0.011 := by norm_num at *; linarith
  set y := x + 0.011
  have m1 : y * avg V u (fun P => max (part V u F P) 0) ≤ y * M + q * y ^ 2 / 5.7 +
      avg V u (fun P => 1.425 * (q * (Λ P - part V u f P) ^ 2)) := by
    have e : y * M + q * y ^ 2 / 5.7 + avg V u (fun P => 1.425 * (q * (Λ P - part V u f P) ^ 2)) =
        avg V u (fun P => y * max (Λ P) 0 + q * y ^ 2 / 5.7 + 1.425 * (q * (Λ P - part V u f P) ^ 2)) := by
      rw [avg_add, avg_add, avg_const huV, hM, avg_mul_left y]
    rw [e, ← avg_mul_left]
    refine avg_mono fun P _ _ => ?_
    rw [hΛ]
    set δ := Λ P - part V u f P
    have a1 := le_max_left (Λ P) 0
    have a2 := le_max_right (Λ P) 0
    have a3 := le_abs_self (q * δ)
    have a4 : max (Λ P + q * δ) 0 ≤ max (Λ P) 0 + |q * δ| := max_le (by linarith) (by linarith [abs_nonneg (q * δ)])
    have a5 := mul_le_mul_of_nonneg_left a4 hy0
    have a6 : y * |q * δ| ≤ q * y ^ 2 / 5.7 + 1.425 * (q * δ ^ 2) := by
      rw [abs_mul, abs_of_pos hq, ← sq_abs δ]
      have : q * y ^ 2 / 5.7 + 1.425 * (q * |δ| ^ 2) - y * (q * |δ|) = q / 5.7 * (y - 2.85 * |δ|) ^ 2 := by ring
      have : 0 ≤ q / 5.7 * (y - 2.85 * |δ|) ^ 2 := by positivity
      linarith
    linarith
  have g2 := weight_rem (V := V) (W := W) (R := rem V u F) (s := 0.1668 * q ^ 2) huV
    (z := z) (by linarith) (by positivity) hTm hTv (avg_rem r g) (by
      refine (rem_sq r g).trans ?_
      have a1 := avg_sq_le (V := V) (a := u) bounds
      have a3 : avg V u (fun P => F P ^ 2) ≤ 0.02774 := by
        rw [eF] at a1
        have : q * (H - x) ≤ 1/37 * 0.027 := by
          have : q * (H - x) ≤ q * H := mul_le_mul_of_nonneg_left (by linarith) hq.le
          exact this.trans (mul_le_mul hq1 hH1 hH0 (by norm_num))
        norm_num at *; linarith
      calc _ ≤ q ^ 4 * 0.02774 := mul_le_mul_of_nonneg_left a3 (by positivity)
        _ ≤ (0.1668 * q ^ 2) ^ 2 := by
          have : 0 ≤ q ^ 4 := by positivity
          norm_num at *; nlinarith)
  have e2 : avg V u (fun P => W P * avg (V \ P) u F) =
      z * (H + q * (H - x)) - q * avg V u (fun P => W P * part V u F P) +
        avg V u (fun P => W P * rem V u F P) := by
    rw [← hTm, ← avg_mul_right, ← avg_mul_left, ← avg_sub, ← avg_add]
    refine avg_congr fun P hP hc => ?_
    rw [expand r g F hP hc, eF]; ring
  rw [e2]
  have e3 : avg V u (fun P => -(G P * part V u F P) + 1.425 * (part V u f P * part V u F P) + 1.425 * (q * (Λ P - part V u f P) ^ 2)) =
      -avg V u (fun P => G P * part V u F P) + 1.425 * avg V u (fun P => part V u f P * part V u F P) +
      avg V u (fun P => 1.425 * (q * (Λ P - part V u f P) ^ 2)) := by
    rw [avg_add, avg_add, avg_mul_left (f := fun P => part V u f P * part V u F P)]
    congr 2
    rw [neg_eq_neg_one_mul, ← avg_mul_left]; exact avg_congr fun _ _ _ => by ring
  rw [e3]
  have g3 : -avg V u (fun P => W P * part V u F P) ≤ -avg V u (fun P => G P * part V u F P) + 1.425 * avg V u (fun P => part V u f P * part V u F P) +
      avg V u (fun P => 1.425 * (q * (Λ P - part V u f P) ^ 2)) + y * M + q * y ^ 2 / 5.7 := by
    linarith
  have g4 := mul_le_mul_of_nonneg_left g3 hq.le
  have g5 : 1.36 * z * (0.1668 * q ^ 2) ≤ 0.2269 * z * q ^ 2 := by
    have : 0 ≤ z * q ^ 2 := by have : 0 ≤ z := by linarith
                               positivity
    norm_num at *; nlinarith
  linarith

/-- the sum over the rows of the linear terms -/
theorem rows {n : ℝ} (x : ι → ℝ) (y G : ℝ) (hI : (I.card : ℝ) = n) (h : ∑ i ∈ I, x i = n * y) :
    ∑ i ∈ I, (-(G * (y + q * (y - x i))) + 1.425 * (x i * (y + q * (y - x i))) + 1.425 * (q * (y - x i) ^ 2)) =
      n * (-(G * y) + 1.425 * y ^ 2) := by
  have e : ∀ i ∈ I, (-(G * (y + q * (y - x i))) + 1.425 * (x i * (y + q * (y - x i))) + 1.425 * (q * (y - x i) ^ 2)) =
      (-(G * y) - G * q * y + 1.425 * q * y ^ 2) + (G * q + 1.425 * y - 1.425 * q * y) * x i := fun i _ => by ring
  rw [sum_congr rfl e, sum_add_distrib, sum_const, nsmul_eq_mul, hI, ← mul_sum, h]; ring

set_option maxHeartbeats 1600000 in
/-- **Case C** -/
theorem Inv.caseC (h : Inv D (l+1) u I V τ) (r : Rate l q) (g : Gr V (l+1) u v w)
    (hx : ∀ i ∈ I, avg V u (ms D i) ≤ 0.145) (hβ : ld V u (mn D I) ≤ 0.28) :
    ∃ i ∈ I, ∃ P ⊆ V, P.card = u ∧ D i P ∧ ∃ τ', Inv D l u (I.erase i) (V \ P) τ' := by
  have hbig := g.big; have huV := uV r g; have hq := r.q0; have hq1 := r.q_small
  have hdpos := r.lpos
  set n : ℝ := (l:ℝ) + 1 with hn
  have hn0 : 0 < n := by linarith
  have hIn : (I.card : ℝ) = n := by rw [h.hI]; push_cast; rfl
  set H := avg V u (mn D I) with hH
  have hH1 : H ≤ 0.027 := h.mean_lt r
  have hH0 : 0 ≤ H := avg_nonneg fun P _ _ => mn_nonneg P
  have hsumx : ∑ i ∈ I, avg V u (ms D i) = n * H := sum_mn r h.hI
  have hx0 : ∀ i, 0 ≤ avg V u (ms D i) := fun i => avg_nonneg fun P _ _ => ms_nonneg i P
  -- the linear parts
  set Λ := part V u (mn D I) with hΛ
  set L : ι → Finset ℕ → ℝ := fun i => part V u (ms D i) with hL
  set Λi : ι → Finset ℕ → ℝ := fun i => part V u (mn D (I.erase i)) with hΛi
  have eΛi : ∀ i ∈ I, ∀ P, Λi i P = Λ P + q * (Λ P - L i P) := fun i hi P => part_erase r hi h.hI P
  have esum : ∀ P, ∑ i ∈ I, L i P = n * Λ P := fun P => by
    rw [hΛ, part_mn, hIn, mul_div_cancel₀ _ hn0.ne']
  set σ := avg V u (fun P => Λ P ^ 2) with hσ
  set M := avg V u (fun P => max (Λ P) 0) with hM
  have hσ0 : 0 ≤ σ := avg_nonneg fun _ _ _ => sq_nonneg _
  have hMσ : 1.49 * σ ≤ M := h.gain r g hβ
  -- the sign test and the weights
  set G : Finset ℕ → ℝ := fun P => ind (0 < Λ P) with hG
  have hG01 : ∀ P, G P = 0 ∨ G P = 1 := fun P => by
    by_cases e : 0 < Λ P
    · exact .inr (ind_of e)
    · exact .inl (ind_not e)
  set z := 0.2 + avg V u G with hz
  have hz0 : 0.2 ≤ z := by
    have : 0 ≤ avg V u G := avg_nonneg fun _ _ _ => ind_nonneg _
    linarith
  set B : ι → Finset ℕ → ℝ := bad D I V u with hB
  have hB01 : ∀ i P, B i P = 0 ∨ B i P = 1 := fun i P => by
    simp only [hB]; unfold bad
    by_cases e : P.card = u ∧ ¬ Good D I V u i P
    · exact .inr (ind_of e)
    · exact .inl (ind_not e)
  have hB0 : ∀ i P, 0 ≤ B i P := fun i P => ind_nonneg _
  have hf01 : ∀ i P, ms D i P = 0 ∨ ms D i P = 1 := fun i P => by
    unfold ms
    by_cases e : D i P
    · exact .inl (ite_eq_left e)
    · exact .inr (ite_eq_right e)
  have hbad : ∀ i ∈ I, avg V u (B i) ≤ 0.011 := fun i hi => h.bad_le r g hi hx hβ
  have hw : ∀ i ∈ I, ∃ t, 0 ≤ t ∧ t ≤ 0.225 ∧
      avg V u (fun P => (1 - ms D i P) * (1 - B i P) * (0.2 + G P + t)) = z ∧
      avg V u (fun P => ((1 - ms D i P) * (1 - B i P) * (0.2 + G P + t)) ^ 2) ≤ (1 + 1.36 ^ 2) * z ^ 2 := by
    intro i hi
    refine weight huV (S := fun P => (1 - ms D i P) * (1 - B i P)) (fun P => ?_) hG01 ?_
    · rcases hf01 i P with a | a <;> rcases hB01 i P with b | b <;> rw [a, b] <;> norm_num
    · have h1 : 1 - avg V u (ms D i) - avg V u (B i) ≤ avg V u (fun P => (1 - ms D i P) * (1 - B i P)) := by
        have e : 1 - avg V u (ms D i) - avg V u (B i) = avg V u (fun P => 1 - ms D i P - B i P) := by
          rw [avg_sub, avg_sub, avg_const huV]
        rw [e]
        refine avg_mono fun P _ _ => ?_
        nlinarith [mul_nonneg (ms_nonneg (D := D) i P) (hB0 i P)]
      have h2 := hbad i hi
      have h3 := hx i hi
      norm_num at *; linarith
  choose! T hT0 hT1 hTm hTv using hw
  set W : ι → Finset ℕ → ℝ := fun i P => (1 - ms D i P) * (1 - B i P) * (0.2 + G P + T i) with hW
  have hrow : ∀ i ∈ I, avg V u (fun P => W i P * avg (V \ P) u (mn D (I.erase i))) ≤
      z * (H + q * (H - avg V u (ms D i))) + q * (avg V u (fun P =>
        -(G P * Λi i P) + 1.425 * (L i P * Λi i P) + 1.425 * (q * (Λ P - L i P) ^ 2)) +
        (avg V u (ms D i) + 0.011) * M + q * (avg V u (ms D i) + 0.011) ^ 2 / 5.7) + 0.2269 * z * q ^ 2 :=
    fun i hi => row_bound r g (hf01 i) (h.inc i hi) mn_bounds
      (mn_inc fun j hj => h.inc j (mem_of_mem_erase hj)) hG01 (hB01 i) (h.bad_anti g) (eΛi i hi) rfl (hx0 i)
      (avg_mn_erase r hi h.hI) hH0 hH1 rfl hz0 (hbad i hi) (hT0 i hi) (hT1 i hi) rfl (hTm i hi) (hTv i hi)
  have t1 : ∑ i ∈ I, avg V u (fun P => -(G P * Λi i P) + 1.425 * (L i P * Λi i P) + 1.425 * (q * (Λ P - L i P) ^ 2)) =
      n * (-M + 1.425 * σ) := by
    rw [← avg_sum]
    have a2 : avg V u (fun P => ∑ i ∈ I, (-(G P * Λi i P) + 1.425 * (L i P * Λi i P) + 1.425 * (q * (Λ P - L i P) ^ 2))) =
        avg V u (fun P => n * (-1 * max (Λ P) 0 + 1.425 * Λ P ^ 2)) := by
      refine avg_congr fun P _ _ => ?_
      rw [sum_congr rfl fun i hi => by rw [eΛi i hi], rows (I := I) (fun i => L i P) (Λ P) (G P) hIn (esum P)]
      have b1 : G P * Λ P = max (Λ P) 0 := by
        by_cases e : 0 < Λ P
        · rw [max_eq_left e.le]; simp only [hG]; rw [ind_of e]; ring
        · rw [max_eq_right (not_lt.mp e)]; simp only [hG]; rw [ind_not e]; ring
      rw [b1]; ring
    rw [a2, avg_mul_left, avg_add, avg_mul_left, avg_mul_left]; ring
  have t2 : ∑ i ∈ I, avg V u (fun P => W i P * avg (V \ P) u (mn D (I.erase i))) < n * (z * (H + 0.24 * q ^ 2)) := by
    refine (sum_le_sum hrow).trans_lt ?_
    have s1 : ∑ i ∈ I, (avg V u (ms D i) + 0.011) ^ 2 ≤ n * 0.0051 := by
      have : ∀ i ∈ I, (avg V u (ms D i) + 0.011) ^ 2 ≤ 0.167 * avg V u (ms D i) + 0.000121 := fun i hi => by
        have a1 := hx i hi
        have a2 := hx0 i
        have := mul_le_mul_of_nonneg_left a1 a2
        norm_num at *; nlinarith
      refine (sum_le_sum this).trans ?_
      rw [sum_add_distrib, ← mul_sum, hsumx, sum_const, nsmul_eq_mul, hIn]
      have := mul_le_mul_of_nonneg_left hH1 hn0.le
      norm_num at *; linarith
    have s2 : ∑ i ∈ I, (z * (H + q * (H - avg V u (ms D i))) + q * (avg V u (fun P =>
        -(G P * Λi i P) + 1.425 * (L i P * Λi i P) + 1.425 * (q * (Λ P - L i P) ^ 2)) +
        (avg V u (ms D i) + 0.011) * M + q * (avg V u (ms D i) + 0.011) ^ 2 / 5.7) + 0.2269 * z * q ^ 2) =
        z * (n * H) + q * (n * (-M + 1.425 * σ) + (n * H + n * 0.011) * M + q * (∑ i ∈ I, (avg V u (ms D i) + 0.011) ^ 2) / 5.7) +
          n * (0.2269 * z * q ^ 2) := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, t1, ← sum_mul,
        ← sum_div, ← mul_sum, ← mul_sum, sum_add_distrib, sum_sub_distrib, hsumx, sum_const, sum_const, sum_const,
        nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, hIn]; ring
    rw [s2]
    have hM0 : 0 ≤ M := avg_nonneg fun _ _ _ => le_max_right _ _
    have c4 : -M + 1.425 * σ + (H + 0.011) * M ≤ 0 := by
      have := mul_le_mul_of_nonneg_right hH1 hM0
      norm_num at *; linarith
    have c5 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hq.le hn0.le) c4
    have c6 := mul_le_mul_of_nonneg_left s1 (sq_nonneg q)
    have c8 : 0 < n * q ^ 2 := by positivity
    have c9 : 0.2 * (n * q ^ 2) ≤ z * (n * q ^ 2) := mul_le_mul_of_nonneg_right hz0 c8.le
    have e : z * (n * H) + q * (n * (-M + 1.425 * σ) + (n * H + n * 0.011) * M + q * (∑ i ∈ I, (avg V u (ms D i) + 0.011) ^ 2) / 5.7) +
          n * (0.2269 * z * q ^ 2) = z * (n * H) + q * n * (-M + 1.425 * σ + (H + 0.011) * M) +
          q ^ 2 * (∑ i ∈ I, (avg V u (ms D i) + 0.011) ^ 2) / 5.7 + 0.2269 * (z * (n * q ^ 2)) := by ring
    rw [e]
    have e' : n * (z * (H + 0.24 * q ^ 2)) = z * (n * H) + 0.24 * (z * (n * q ^ 2)) := by ring
    rw [e']
    norm_num at *; linarith
  have t3 : ∑ i ∈ I, avg V u (fun P => W i P * avg (V \ P) u (mn D (I.erase i))) <
      ∑ i ∈ I, avg V u (fun P => W i P * (H + 0.24 * q ^ 2)) := by
    refine t2.trans_eq ?_
    rw [sum_congr rfl fun i hi => by rw [avg_mul_right, hTm i hi], sum_const, nsmul_eq_mul, hIn]
  obtain ⟨i, hi, h1⟩ := exists_lt_of_sum_lt t3
  obtain ⟨P, hP, hPc, h2⟩ := exists_pos (V := V) (a := u)
    (f := fun P => W i P * (H + 0.24 * q ^ 2) - W i P * avg (V \ P) u (mn D (I.erase i)))
    (by rw [avg_sub]; linarith)
  rw [← mul_sub] at h2
  have hWne : W i P ≠ 0 := fun e => by rw [e, zero_mul] at h2; exact lt_irrefl _ h2
  have hW0 : 0 ≤ W i P := by
    have a4 := hT0 i hi
    simp only [hW]
    rcases hf01 i P with a | a <;> rcases hB01 i P with b | b <;> rcases hG01 P with c | c <;> rw [a, b, c] <;> norm_num at * <;> linarith
  have hWpos := lt_of_le_of_ne hW0 hWne.symm
  have h3 : avg (V \ P) u (mn D (I.erase i)) < H + 0.24 * q ^ 2 := by
    have := (mul_pos_iff_of_pos_left hWpos).mp h2; linarith
  have hD : D i P := by
    by_contra e; apply hWne; simp only [hW]; rw [ms_not e]; ring
  have hgood : Good D I V u i P := by
    by_contra e; apply hWne; simp only [hW, hB, bad]; rw [ind_of ⟨hPc, e⟩]; ring
  refine h.reset r hi hP hPc hD hgood.1 h3.le ?_
  have b1 := (h.i1_next r (h3.le.trans (add_le_add mean_le_pot le_rfl))).trans (next_bound r).2
  have := hgood.2; norm_num at *; linarith
end Parts
