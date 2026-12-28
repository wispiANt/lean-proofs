module

public import Joined.Long.MassMean

@[expose] public section

/-! **The field `uniform` of `TrialStop`** (32.6(1) uniformly in the offset, for §33.5): |T| times the
error of the local masses tends to zero in probability, uniformly over the second offset. -/



open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowLong

/-- The Gaussian value of the local mass for the experiment `D`, the function `d` of `TrialStop`. -/
noncomputable def limitMass (D : CutoffExperiment) (hm : ∀ i, (D.b i).m ≤ (D.a i).n) (χ : ℝ → ℝ)
    (i : ℕ) : ℝ → ℝ :=
  localLimit χ (((D.b i).K : ℝ) / (((D.b i).m : ℝ) - (D.b i).K))
    (Real.sqrt (localVariance (D.b i) (innerCoeff (D.b i) (hm i) (D.coeff i))
      (outerCoeff (D.b i) (hm i) (D.coeff i)) (D.b i).P))

/-- The mean of the error in the normalized sizes `R/P`, `S/P`. -/
theorem meanError_le {a : Parameters} (b : Split a) {θ θ' C C₀ c₁ ℓ R S E v P : ℝ} {L : ℕ}
    (hP : 1 ≤ P) (hPK : P^2 = b.K) (hc₁ : 0 < c₁) (hg : c₁ * (b.K : ℝ) ≤ b.g)
    (hS : 1 ≤ S) (hSR : S ≤ R) (hRP : R ≤ P) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hℓ : 0 ≤ ℓ) (hv : 0 ≤ v)
    (hL : (L : ℝ) + 1 ≤ ℓ * R) (hE : E = 2 * C * S^2)
    (h0 : 0 ≤ θ) (h0' : 0 ≤ θ') (h1 : b.K * θ ≤ E) (h1' : b.g * θ' ≤ E) :
    R * meanError b θ θ' C C₀ P S (v * S^2) L ≤
      (C₀ * (16 * C^2 + 2 * C * (1 + 1/c₁)) + 3 * C * ℓ * (1 + 1/c₁) +
        (1 + v) * (ℓ * (1 + 1/c₁) + 1) + v * (1 + 1/c₁)) * (R^2 / b.K) +
      (1 + v) * (R * S / P * imbalance b) := by
  have hP0 : 0 < P := by linarith
  have hK : (0:ℝ) < b.K := by rw [← hPK]; positivity
  have hg0 : (0:ℝ) < b.g := (mul_pos hc₁ hK).trans_le hg
  have hR : 0 < R := by linarith
  set w := 1 + 1/c₁ with hw
  have hw0 : 0 < w := by positivity
  -- reciprocals
  have hig : 1 / (b.g : ℝ) ≤ 1/c₁ * (1 / b.K) := by
    rw [one_div_mul_one_div]; exact one_div_le_one_div_of_le (mul_pos hc₁ hK) hg
  have hsum : 1 / (b.K : ℝ) + 1 / b.g ≤ w * (1 / b.K) := by rw [hw]; linarith
  have hθ : θ ≤ E * (1 / b.K) := by rw [mul_one_div, le_div_iff₀ hK]; linarith
  have hθ' : θ' ≤ E * (1 / b.g) := by rw [mul_one_div, le_div_iff₀ hg0]; linarith
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hθs : θ + θ' ≤ E * (w * (1 / b.K)) := by
    have := mul_le_mul_of_nonneg_left hsum hE0; linarith
  -- normalized sizes
  set x := R / P with hx
  set y := S / P with hy
  set z := 1 / P with hz
  have hz0 : 0 < z := by positivity
  have hzy : z ≤ y := div_le_div_of_nonneg_right hS hP0.le
  have hyx : y ≤ x := div_le_div_of_nonneg_right hSR hP0.le
  have hx1 : x ≤ 1 := (div_le_one hP0).mpr hRP
  have eR : R = x * P := by rw [hx]; field_simp
  have eS : S = y * P := by rw [hy]; field_simp
  have eK : 1 / (b.K : ℝ) = z^2 := by rw [← hPK, hz]; field_simp
  have eX : R^2 / b.K = x^2 := by rw [← hPK, hx]; field_simp
  have ezP : z * P = 1 := by rw [hz]; field_simp
  have hy0 : 0 < y := hz0.trans_le hzy
  have hx0 : 0 < x := hy0.trans_le hyx
  have t1 : y^2 * x ≤ x^2 := by nlinarith only [mul_le_mul hyx (hyx.trans hx1) hy0.le hx0.le, hx0, hy0]
  have hzx1 : z ≤ 1 := by linarith
  have t2 : z * (y^2 * x) ≤ x^2 := (mul_le_of_le_one_left (by positivity) hzx1).trans t1
  have t3 : x^2 * y^2 ≤ x^2 := mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ hy0.le (hyx.trans hx1))
  have t4 : x^2 * y ≤ x^2 := mul_le_of_le_one_right (by positivity) (hyx.trans hx1)
  have t5 : x * y ≤ x^2 := by nlinarith only [mul_le_mul_of_nonneg_left hyx hx0.le]
  -- the constant term
  have c1 : R * massConst b θ θ' C C₀ P L ≤ (C₀ * (16 * C^2 + 2 * C * w) + 3 * C * ℓ * w) * x^2 := by
    have e : R * massConst b θ θ' C C₀ P L = C₀ * (4 * C * (b.K * θ + b.g * θ') * (R / P^3) +
        (θ + θ') * (R / P^2)) + 3/2 * ((L + 1) * (R * ((θ + θ') / P^2))) := by
      unfold massConst; ring
    rw [e]
    have a1 : 4 * C * (b.K * θ + b.g * θ') * (R / P^3) ≤ 16 * C^2 * x^2 := by
      calc _ ≤ 4 * C * (E + E) * (R / P^3) := by gcongr
        _ = 16 * C^2 * (y^2 * x) := by rw [hE, eS, eR]; field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left t1 (by positivity)
    have a2 : (θ + θ') * (R / P^2) ≤ 2 * C * w * x^2 := by
      calc _ ≤ E * (w * (1 / b.K)) * (R / P^2) := by gcongr
        _ = 2 * C * w * (z * (y^2 * x)) := by rw [hE, eK, eS, eR, hz]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left t2 (by positivity)
    have a3 : ((L:ℝ) + 1) * (R * ((θ + θ') / P^2)) ≤ 2 * C * ℓ * w * x^2 := by
      calc _ ≤ ℓ * R * (R * (E * (w * (1 / b.K)) / P^2)) := by gcongr
        _ = 2 * C * ℓ * w * (x^2 * y^2) := by rw [hE, eK, eS, eR, hz]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left t3 (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add a1 a2) hC₀, a3]
  have c2 : R * (massLinear b P L * ((S + v * S^2 / S) / 2)) ≤
      (1 + v) * (ℓ * w + 1) * x^2 + (1 + v) * (R * S / P * imbalance b) := by
    have hi : 0 ≤ imbalance b := abs_nonneg _
    have e : R * (massLinear b P L * ((S + v * S^2 / S) / 2)) = (1 + v) / 2 *
        (L * (1 / b.K + 1 / b.g) * (R * S / P) + R * S / P * imbalance b + R * S / P^2) := by
      unfold massLinear; field_simp
    rw [e]
    have a1 : (L:ℝ) * (1 / b.K + 1 / b.g) * (R * S / P) ≤ ℓ * w * x^2 := by
      have hL' : (L:ℝ) ≤ ℓ * R := by linarith
      calc _ ≤ ℓ * R * (w * (1 / b.K)) * (R * S / P) := by gcongr
        _ = ℓ * w * (x^2 * y) := by rw [eK, eS, eR, hz]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left t4 (by positivity)
    have a2 : R * S / P^2 ≤ x^2 := by
      calc _ = x * y := by rw [eS, eR]; field_simp
        _ ≤ _ := t5
    have a3 : 0 ≤ R * S / P * imbalance b := by positivity
    have a4 : 0 ≤ ℓ * w * x^2 + x^2 := by positivity
    have h := mul_le_mul_of_nonneg_left (show L * (1 / (b.K:ℝ) + 1 / b.g) * (R * S / P) +
      R * S / P * imbalance b + R * S / P^2 ≤ 2 * (ℓ * w * x^2 + x^2 + R * S / P * imbalance b) by
        linarith) (show 0 ≤ (1 + v) / 2 by positivity)
    exact h.trans_eq (by ring)
  have c3 : R * (massSquare b P * (v * S^2)) ≤ v * w * x^2 := by
    calc _ = v / 2 * ((1 / b.K + 1 / b.g) * (R * S^2 / P^2)) := by unfold massSquare; ring
      _ ≤ v / 2 * (w * (1 / b.K) * (R * S^2 / P^2)) := by gcongr
      _ = v / 2 * w * (z * (y^2 * x)) := by rw [eK, eS, eR, hz]; field_simp
      _ ≤ v / 2 * w * x^2 := mul_le_mul_of_nonneg_left t2 (by positivity)
      _ ≤ _ := by nlinarith only [show 0 ≤ v * w * x^2 by positivity]
  rw [eX]
  unfold meanError
  rw [mul_add, mul_add]
  refine (add_le_add (add_le_add c1 c2) c3).trans_eq ?_
  ring

/-- **The field `uniform` of `TrialStop`**, with `d = limitMass D hm χ`, from the energy bound of
the scores and the sizes. The moments of `T` are not needed, only `|T| ≤ H ≤ R`. The condition
`hbal` follows from the sizes of the free labels (`balance_of_free`). -/
theorem uniform_local_mass {D : CutoffExperiment} (hm : ∀ i, (D.b i).m ≤ (D.a i).n)
    {u₀ : (i : ℕ) → Fin (D.tests i).count} {χ : ℝ → ℝ} {A c₁ C : ℝ} {S R : ℕ → ℝ} {N H : ℕ → ℕ}
    (hχ : SmoothCut χ A) (hD : D.Valid c₁) (hc₁ : 0 < c₁) (hC : 0 ≤ C)
    (hone : ∀ᶠ i in atTop, ∀ u, u = u₀ i) (hrate : Rates S R fun i => ((D.b i).K : ℝ))
    (hcoeff : ∀ᶠ i in atTop, ∀ x, |D.coeff i x| ≤ C)
    (henergy : ∀ᶠ i in atTop, ∑ x, (D.coeff i x)^2 ≤ C * ((D.a i).r : ℝ) * (S i)^2)
    (hbd : ∀ᶠ i in atTop, ∀ o u, |(D.tests i).cutoff o u| ≤ (H i : ℤ))
    (hH : ∀ᶠ i in atTop, (H i : ℝ) ≤ R i) (hN : ∀ᶠ i in atTop, (N i : ℝ) ≤ C * R i)
    (hbal : Tendsto (fun i => R i * S i / (D.b i).P * imbalance (D.b i)) atTop (𝓝 0)) :
    ∀ η : ℝ, 0 < η → Tendsto (fun i => (D.tests i).average fun o u =>
      let t := (D.tests i).cutoff o u
      open Classical in
      if ∃ z ∈ Icc (-(N i : ℤ)) (N i), η < |(t : ℝ)| *
        |localMass (D.b i) (hm i) (D.coeff i) (D.b i).P χ o t (z - t) -
          limitMass D hm χ i (score (D.coeff i) ((chainOfOrders o).row t) / (D.b i).P)| then 1 else 0)
      atTop (𝓝 0) := by
  classical
  intro η hη
  obtain ⟨C₀, hC₀, hfin⟩ := local_mass_uniform
  have hA := hχ.pos
  set v := 32832 * (1 + C^2) * (2 * C) with hv
  have hv0 : 0 ≤ v := by positivity
  set ℓ := C + 2
  set B := C₀ * (16 * C^2 + 2 * C * (1 + 1/c₁)) + 3 * C * ℓ * (1 + 1/c₁) +
        (1 + v) * (ℓ * (1 + 1/c₁) + 1) + v * (1 + 1/c₁)
  have hlim : Tendsto (fun i => A / η * (B * ((R i)^2 / (D.b i).K) +
      (1 + v) * (R i * S i / (D.b i).P * imbalance (D.b i)))) atTop (𝓝 0) := by
    simpa using ((hrate.square.const_mul B).add (hbal.const_mul (1 + v))).const_mul (A / η)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hD.valid] with i hv
    exact average_nonneg _ hv _ fun _ _ => by dsimp only; split_ifs <;> norm_num
  have hsm : ∀ᶠ i in atTop, R i / Real.sqrt (D.b i).K < min (1/(4*(C+1))) (c₁/(4*(C+1))) :=
    hrate.small.eventually (gt_mem_nhds (lt_min (by positivity) (by positivity)))
  filter_upwards [hD.valid, hone, hD.size, hD.rate, hD.centered, hcoeff, henergy, hbd, hH, hN,
    hrate.one_le, hsm, hD.central.eventually_ge_atTop (max 16 (16 / c₁))]
    with i hval h1 hs hr hcen hco hen hb hHR hNR hSR hsmall hKbig
  have hK16 : (16:ℝ) ≤ (D.b i).K := (le_max_left _ _).trans hKbig
  have hKc : 16 ≤ c₁ * (D.b i).K := by
    have := (le_max_right _ _).trans hKbig
    rwa [div_le_iff₀ hc₁, mul_comm] at this
  have hK0 : (0:ℝ) < (D.b i).K := by linarith
  obtain ⟨-, s2, s3, s4⟩ := hs
  have hg16 : (16:ℝ) ≤ (D.b i).g := hKc.trans s2
  have hP2 : (D.b i).P^2 = (D.b i).K := Real.sq_sqrt hK0.le
  have hP0 : 0 < (D.b i).P := Real.sqrt_pos.mpr hK0
  have hP1 : 1 ≤ (D.b i).P := by nlinarith only [hP2, hK16, hP0]
  have hPK : (D.b i).P ≤ (D.b i).K := by nlinarith only [hP2, hP1]
  change R i / (D.b i).P < _ at hsmall
  rw [lt_min_iff, div_lt_iff₀ hP0, div_lt_iff₀ hP0] at hsmall
  have q0 : 4 * (C + 1) * R i ≤ (D.b i).P := by
    have := mul_le_mul_of_nonneg_left hsmall.1.le (show 0 ≤ 4 * (C + 1) by positivity)
    refine this.trans_eq ?_; field_simp
  have q1 : 4 * (C + 1) * R i ≤ (D.b i).K := q0.trans hPK
  have q2 : 4 * (C + 1) * R i ≤ (D.b i).g := by
    have := mul_le_mul_of_nonneg_left hsmall.2.le (show 0 ≤ 4 * (C + 1) by positivity)
    have e : 4 * (C + 1) * (c₁ / (4 * (C + 1)) * (D.b i).P) = c₁ * (D.b i).P := by field_simp
    rw [e] at this
    exact (this.trans (mul_le_mul_of_nonneg_left hPK hc₁.le)).trans s2
  have hR1 : 1 ≤ R i := hSR.1.trans hSR.2
  have hRP : R i ≤ (D.b i).P := by nlinarith only [q0, hR1, mul_nonneg hC (show 0 ≤ R i by linarith)]
  have n1 : 4 * (N i + H i) ≤ (D.b i).K := by
    have : 4 * ((N i : ℝ) + H i) ≤ (D.b i).K := by linarith
    exact_mod_cast this
  have n2 : 4 * (N i + H i) ≤ (D.b i).g := by
    have : 4 * ((N i : ℝ) + H i) ≤ (D.b i).g := by linarith
    exact_mod_cast this
  have n3 : 16 ≤ (D.b i).K := by exact_mod_cast hK16
  have n4 : 16 ≤ (D.b i).g := by exact_mod_cast hg16
  have hS0 : 0 < S i := by linarith [hSR.1]
  have hen' {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ((D.a i).r : ℝ) * ρ ≤ 2) :
      ρ * ∑ x, (D.coeff i x)^2 ≤ 2 * C * (S i)^2 := by
    refine (mul_le_mul_of_nonneg_left hen hρ).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hC (sq_nonneg (S i)))]
  have e1 := hen' (ρ := ((D.b i).K : ℝ) / (D.b i).m) (by positivity) hr.1.2
  have e2 := hen' (ρ := ((D.b i).g : ℝ) / (D.b i).N) (by positivity) hr.2.2
  obtain ⟨sI, sO⟩ := inner_square_le (D.b i) (hm i) (D.coeff i)
  have part {n k : ℕ} {d : Fin n → ℝ} (hs : ∑ x, (d x)^2 ≤ ∑ x, (D.coeff i x)^2)
      (he : ((k : ℝ) / n) * ∑ x, (D.coeff i x)^2 ≤ 2 * C * (S i)^2) :
      k * meanSquare d ≤ 2 * C * (S i)^2 := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hs
      (show (0:ℝ) ≤ (k:ℝ) / n by positivity)).trans he)
    unfold meanSquare; ring
  rw [average_single _ hval h1]
  have hbound := hfin (D.b i) (hm i) (P := (D.b i).P) (S := S i) (N := N i)
    (fun o => (D.tests i).cutoff o (u₀ i)) hχ hP0 hS0 hη hcen hco (by omega) (by omega) s3 s4
    n1 n2 e1 e2 fun o => hb o _
  refine hbound.trans ?_
  have hθ := mean_square_nonneg (c := innerCoeff (D.b i) (hm i) (D.coeff i))
  have hθ' := mean_square_nonneg (c := outerCoeff (D.b i) (hm i) (D.coeff i))
  have hfinal := meanError_le (D.b i) (v := v) (ℓ := ℓ) (L := N i + H i) (E := 2 * C * (S i)^2)
    hP1 hP2 hc₁ s2 hSR.1 hSR.2 hRP hC hC₀.le (by positivity) hv0 (by
      push_cast
      have : ℓ * R i = C * R i + R i + R i := by simp only [ℓ]; ring
      linarith) rfl hθ hθ' (part sI e1) (part sO e2)
  have hE : 32832 * (1 + C^2) * (2 * C * (S i)^2) = v * (S i)^2 := by rw [hv]; ring
  rw [hE]
  set M := meanError (D.b i) (meanSquare (innerCoeff (D.b i) (hm i) (D.coeff i)))
    (meanSquare (outerCoeff (D.b i) (hm i) (D.coeff i))) C C₀ (D.b i).P (S i) (v * (S i)^2) (N i + H i)
  have hM : 0 ≤ M := by
    have : 0 ≤ imbalance (D.b i) := abs_nonneg _
    simp only [M]
    unfold meanError massConst massLinear massSquare
    positivity
  calc (H i : ℝ) * A / η * M = A / η * (H i * M) := by ring
    _ ≤ A / η * (R i * M) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left hfinal (by positivity)

/-- The balance condition for the free labels of designs: `r` rows miss either part by `O(r)`. -/
theorem balance_of_free {D : CutoffExperiment} {c₁ C : ℝ} {S R : ℕ → ℝ} (hD : D.Valid c₁)
    (hc₁ : 0 < c₁) (hC : 0 ≤ C) (hrate : Rates S R fun i => ((D.b i).K : ℝ))
    (hr : ∀ᶠ i in atTop, 2 ≤ (D.a i).r)
    (hfree : ∀ᶠ i in atTop, |((D.b i).m : ℝ) - (D.a i).r * (D.b i).K| ≤ C * (D.a i).r ∧
      |((D.b i).N : ℝ) - (D.a i).r * (D.b i).g| ≤ C * (D.a i).r) :
    Tendsto (fun i => R i * S i / (D.b i).P * imbalance (D.b i)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun i => C * (1 + 1/c₁) * ((R i)^2 / (D.b i).K)) atTop (𝓝 0) := by
    simpa using hrate.square.const_mul (C * (1 + 1/c₁))
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hrate.one_le] with i h
    have h1 : 0 ≤ R i * S i := mul_nonneg (by linarith [h.1, h.2]) (by linarith [h.1])
    exact mul_nonneg (div_nonneg h1 (Real.sqrt_nonneg _)) (abs_nonneg _)
  filter_upwards [hrate.one_le, hD.size, hr, hfree, hD.central.eventually_ge_atTop 1]
    with i hSR hs hr hf hK
  have hK0 : (0:ℝ) < (D.b i).K := by linarith
  have hg0 : (0:ℝ) < (D.b i).g := (mul_pos hc₁ hK0).trans_le hs.2.1
  have hP1 : 1 ≤ (D.b i).P := Real.one_le_sqrt.mpr hK
  have h1 := imbalance_le (D.b i) (r := (D.a i).r) (by exact_mod_cast hr) hC
    (by exact_mod_cast hK0) (by exact_mod_cast hg0) hs.2.2.1 hs.2.2.2 hf.1 hf.2
  have hig : 1 / ((D.b i).g : ℝ) ≤ 1/c₁ * (1 / (D.b i).K) := by
    rw [one_div_mul_one_div]; exact one_div_le_one_div_of_le (mul_pos hc₁ hK0) hs.2.1
  have h2 : imbalance (D.b i) ≤ C * (1 + 1/c₁) * (1 / (D.b i).K) := by
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left hig hC
    calc C / (D.b i).K + C / (D.b i).g = C * (1 / (D.b i).K) + C * (1 / (D.b i).g) := by ring
      _ ≤ C * (1 / (D.b i).K) + C * (1/c₁ * (1 / (D.b i).K)) := by linarith
      _ = _ := by ring
  have h3 : R i * S i / (D.b i).P ≤ (R i)^2 := by
    have h4 : 0 ≤ R i * S i := mul_nonneg (by linarith [hSR.1, hSR.2]) (by linarith [hSR.1])
    refine (div_le_self h4 hP1).trans ?_
    nlinarith only [hSR.1, hSR.2]
  calc _ ≤ (R i)^2 * (C * (1 + 1/c₁) * (1 / (D.b i).K)) :=
        mul_le_mul h3 h2 (abs_nonneg _) (sq_nonneg _)
    _ = _ := by ring

end WindowLong
