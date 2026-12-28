module

public import Joined.Long.LongFacts

@[expose] public section

/-! §33.4(a). The full tilt gives the rounding when αS² is bounded below. -/

open Finset Filter Window LastTools WindowTree
open scoped Topology

namespace WindowLong

/-- When αS² is bounded below the two rates agree to first order. -/
theorem rates_agree {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K q)
    {c : ℝ} (hc : 0 < c) (hslope : ∀ᶠ i in atTop, c ≤ slopeCost s K q i) :
    Tendsto (fun i => (Split.pure (s.params i) (K i)).α / (Split.pure (s.params i) (K i)).β)
      atTop (𝓝 1) := by
  obtain ⟨C, -, hF⟩ := long_facts h
  obtain ⟨hs, -, hCase, -, hLoc, -, -, -, -, -⟩ := h
  rcases (location_width_assumptionA hs hCase hLoc (c₁ := 1/3) le_rfl).2.2.2 with h | ⟨-, D, hD, h⟩
  · exact h
  · exfalso
    obtain ⟨i, hi, hsl, hF⟩ := (h.and (hslope.and (hF (c / (2 * D)) (by positivity)))).exists
    have hK : (0 : ℝ) < K i := by linarith [hF.K_pos]
    rw [abs_of_pos (add_pos hF.alpha_pos hF.beta_pos), abs_of_pos (by positivity)] at hi
    have hα : (Split.pure (s.params i) (K i)).α ≤ D * (1 / K i) := by linarith [hF.beta_pos]
    have : slopeCost s K q i ≤ D * (1 / K i) * (c / (2 * D) * K i) :=
      mul_le_mul hα hF.scale_le (sq_nonneg _) (by positivity)
    have e : D * (1 / (K i : ℝ)) * (c / (2 * D) * K i) = c / 2 := by field_simp
    rw [e] at this
    linarith

theorem repeats_cast {a : Parameters} {z : ℕ} (hz : (z : ℝ) ≤ a.t + a.u) :
    (repeats a z : ℝ) = a.t + a.u - z := by
  have h : (0 : ℤ) ≤ (a.t : ℤ) + a.u - z := by
    have : (z : ℝ) ≤ ((a.t : ℤ) + a.u : ℤ) := by push_cast; exact hz
    have : (z : ℤ) ≤ (a.t : ℤ) + a.u := by exact_mod_cast this
    linarith
  have h2 : ((repeats a z : ℕ) : ℤ) = (a.t : ℤ) + a.u - z := Int.toNat_of_nonneg h
  exact_mod_cast congrArg (fun v : ℤ => (v : ℝ)) h2

theorem holes_cast {a : Parameters} {z : ℕ} (hz : (z : ℝ) ≤ a.t) :
    (holes a z : ℝ) = a.t - z := Nat.cast_sub (by exact_mod_cast hz)

/-- Finite form of the linear gain of the full design. -/
theorem full_gain {a : Parameters} {K : ℕ} {q : PrecisionScore a.n} {C ε θ : ℝ} {z : ℕ}
    (hε : 0 < ε) (hε' : ε ≤ 1) (hθ : 0 < θ) (hθ' : θ ≤ 1/6) (hC : 0 < C)
    (hF : LongFacts a K q C (min (θ^2 / 6) (θ * ε / (6 * (1 + 2 * C)))))
    (hz : (z : ℝ) ≤ θ / 400 * a.r)
    (hαβ : (Split.pure a K).α ≤ (1 + θ/2) * (Split.pure a K).β) :
    (1 - 6 * θ) * (Split.pure a K).α / a.r *
        ∑ x, signedCoeff (Split.pure a K).m q.coeff x *
          fullTilt ε (signedCoeff (Split.pure a K).m q.coeff x) ≤
      rowMean (Split.pure a K) z q.coeff (fullInclusion (Split.pure a K) z
        fun x => 1 - fullTilt ε (signedCoeff (Split.pure a K).m q.coeff x)) := by
  set b := Split.pure a K with hb
  set y := signedCoeff b.m q.coeff with hy
  set τ := min (θ^2 / 6) (θ * ε / (6 * (1 + 2 * C)))
  have hτ₁ : τ ≤ θ^2 / 6 := min_le_left _ _
  have hτ₂ : τ ≤ θ * ε / (6 * (1 + 2 * C)) := min_le_right _ _
  have hr := hF.r_pos
  have hrt := hF.r_le
  have ht : (0 : ℝ) < a.t := by linarith
  have hu := hF.u_nonneg
  have hzt : (z : ℝ) ≤ θ / 4 * a.t := by
    have := mul_le_mul_of_nonneg_left hrt (by positivity : 0 ≤ θ / 400); linarith
  have hztu : (z : ℝ) ≤ θ / 4 * (a.t + a.u) := hzt.trans (by gcongr; linarith)
  have hzt' : (z : ℝ) ≤ a.t := by nlinarith only [hzt, hθ', ht]
  have hh := holes_cast (a := a) hzt'
  have hh' := repeats_cast (a := a) (z := z) (by linarith)
  have hα := hF.alpha_pos
  have hβ := hF.beta_pos
  have hrates := hF.rates
  have hτs : τ ≤ 1/6 := by nlinarith only [hτ₁, hθ, hθ']
  have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) < b.m := by
    rw [hF.m_eq]; have := hF.K_pos; positivity
  have hαm := hF.alpha_eq
  have hβN := hF.beta_eq
  have hN := hF.N_pos
  -- the design leaves half of the outside part
  have hNr : (b.N : ℝ) / 2 ≤ b.N - repeats a z := by
    have h1 : b.β * b.N ≤ 1/6 * b.N := mul_le_mul_of_nonneg_right (by linarith) hN.le
    rw [hh']; linarith
  have hrow := row_mean_eq b z q.coeff (fullInclusion b z fun x => 1 - fullTilt ε (y x))
    hF.sum_in hF.sum_out (by rw [hF.outside_eq, hh']; ring) (by linarith)
  have hIcard : (initialSegment a.n b.m).card = b.m := card_initialSegment hF.m_le
  have hOcard : ((initialSegment a.n b.m)ᶜ).card = b.N := by
    rw [card_compl, Fintype.card_fin, hIcard]; rfl
  have hsq (M : Finset (Fin a.n)) : ∑ x ∈ M, (y x)^2 ≤ a.r * q.scale^2 := by
    rw [← hF.sum_sq]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ M) fun _ _ _ => sq_nonneg _).trans_eq ?_
    exact sum_congr rfl fun x _ => signed_sq _ _ _
  have hVK : (a.r : ℝ) * q.scale^2 ≤ θ^2 / 6 * (a.r * K) := by
    have := mul_le_mul_of_nonneg_left (hF.scale_le.trans
      (mul_le_mul_of_nonneg_right hτ₁ (Nat.cast_nonneg _))) hr.le
    linarith
  have hsmall (M h : ℝ) (hM : 0 < M) (hh : h ≤ 2 * (τ * M)) (hh0 : 0 ≤ h) :
      h * (1 + 2 * C) ≤ θ / 3 * (ε * M) := by
    calc _ ≤ 2 * (θ * ε / (6 * (1 + 2 * C)) * M) * (1 + 2 * C) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact hh.trans (by gcongr)
      _ = _ := by field_simp; norm_num
  have hαle : b.α ≤ τ := by linarith
  have hβle : b.β ≤ τ := by linarith
  -- inside
  obtain ⟨k, hk⟩ : ∃ k, holes a z = k + 1 := Nat.exists_eq_succ_of_ne_zero (by
    intro h0
    rw [h0] at hh
    push_cast at hh
    nlinarith only [hh, hzt, hθ', ht])
  have hkr : (k : ℝ) + 1 = a.t - z := by rw [← hh, hk]; push_cast; ring
  have hIn := full_part_gain (initialSegment a.n b.m) y k (C := C) (ε := ε) (A := b.α)
    (mult := a.r * b.K / (b.m - holes a z)) (rows := a.r) (θ := θ)
    (sum_signed_in _ hF.sum_in) (fun x _ => by rw [hy, signed_abs]; exact hF.coeff_le x)
    hε hε' hr hα.le hθ.le hθ'
    (by
      rw [hIcard, ← hk]
      have h1 : holes a z ≤ a.t := Nat.sub_le _ _
      exact h1.trans (Nat.le_add_right _ _))
    (by
      have hKp : (1 : ℝ) ≤ K := hF.K_pos
      have h1 : (b.m : ℝ) - holes a z = a.r * K + z := by rw [hF.m_eq, hh]; ring
      have h2 : (0 : ℝ) < a.r * K := by positivity
      rw [h1, le_div_iff₀ (by linarith)]
      have h3 : (z : ℝ) ≤ θ * (a.r * K) := by
        have : (a.r : ℝ) ≤ a.r * K := le_mul_of_one_le_right hr.le hKp
        nlinarith only [hz, this, hθ, hr]
      change (1 - θ) * (a.r * K + z) ≤ a.r * K
      nlinarith only [h3, hθ, hz0])
    (by rw [hIcard, mul_assoc, hαm, hkr]; linarith)
    (by
      rw [hIcard, hkr]
      refine hsmall _ _ hm0 ?_ (by linarith)
      have : b.α * b.m ≤ τ * b.m := mul_le_mul_of_nonneg_right hαle hm0.le
      have h0 : 0 ≤ τ * b.m := (mul_pos hα hm0).le.trans this
      linarith)
    (sum_abs_le_of_sq _ _ hθ.le (hsq _) (by
      rw [hIcard, hF.m_eq]
      have h0 : 0 ≤ θ^2 * (a.r * (K : ℝ)) := by positivity
      have h1 : 0 ≤ θ^2 * (a.t : ℝ) := by positivity
      linarith))
  -- outside
  obtain ⟨l, hl⟩ : ∃ l, repeats a z = l + 1 := Nat.exists_eq_succ_of_ne_zero (by
    intro h0
    rw [h0] at hh'
    push_cast at hh'
    nlinarith only [hh', hzt, hθ', ht, hu])
  have hlr : (l : ℝ) + 1 = a.t + a.u - z := by rw [← hh', hl]; push_cast; ring
  have hOut := full_part_gain (initialSegment a.n b.m)ᶜ y l (C := C) (ε := ε) (A := b.α)
    (mult := 1 - z / (b.N - repeats a z)) (rows := a.r) (θ := θ)
    (sum_signed_out _ hF.sum_out) (fun x _ => by rw [hy, signed_abs]; exact hF.coeff_le x)
    hε hε' hr hα.le hθ.le hθ'
    (by
      rw [hOcard, ← hl]
      exact_mod_cast (show (repeats a z : ℝ) ≤ b.N by linarith))
    (by
      have h1 : (z : ℝ) / (b.N - repeats a z) ≤ θ := by
        rw [div_le_iff₀ (by linarith)]
        have h2 : (z : ℝ) ≤ θ / 4 * (1/6 * b.N) := by
          refine hztu.trans ?_
          rw [← hβN]
          gcongr
          linarith
        have h3 := mul_le_mul_of_nonneg_left hNr hθ.le
        have h4 : 0 ≤ θ * (b.N : ℝ) := by positivity
        linarith
      linarith)
    (by
      rw [hOcard, hlr]
      have h1 : (1 - θ) * b.α ≤ (1 - θ/2) * b.β := by
        have h2 := mul_le_mul_of_nonneg_left hαβ (by linarith : 0 ≤ 1 - θ)
        have h3 : 0 ≤ θ^2 * b.β := by positivity
        nlinarith only [h2, h3]
      have h2 := mul_le_mul_of_nonneg_right h1 hN.le
      rw [mul_assoc (1 - θ/2), hβN] at h2
      linarith)
    (by
      rw [hOcard, hlr]
      refine hsmall _ _ hN ?_ (by linarith)
      have : b.β * b.N ≤ τ * b.N := mul_le_mul_of_nonneg_right hβle hN.le
      have h0 : 0 ≤ τ * b.N := (mul_pos hβ hN).le.trans this
      linarith)
    (sum_abs_le_of_sq _ _ hθ.le (hsq _) (by
      rw [hOcard]
      have h1 : (a.r : ℝ) * K / 3 ≤ a.r * b.g := by
        have := mul_le_mul_of_nonneg_left hF.g_ge hr.le
        linarith
      have h2 : (a.r : ℝ) * b.g ≤ 2 * b.N := by
        rw [hF.outside_eq]
        have : b.β * b.N ≤ 1/6 * b.N := mul_le_mul_of_nonneg_right (by linarith) hN.le
        linarith
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg θ)
      linarith))
  rw [hrow, ← sum_add_sum_compl (initialSegment a.n b.m), mul_add]
  refine add_le_add (hIn.trans_eq ?_) (hOut.trans_eq ?_)
  · unfold markedGain
    rw [← hk]
    congr 1
    exact sum_congr rfl fun x hx => by unfold fullInclusion; rw [ite_eq_left hx]
  · unfold markedGain
    rw [← hl]
    congr 1
    exact sum_congr rfl fun x hx => by
      unfold fullInclusion; rw [ite_eq_right (mem_compl.mp hx)]

/-- §33.4(a) from Proposition 33.3 for the full tilt. -/
theorem full_rounding {δ₀ : ℝ} (h33 : Stmt_33_3_full δ₀) {s : Sequence} {K : ℕ → ℕ}
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K q)
    {c : ℝ} (hc : 0 < c) (hslope : ∀ᶠ i in atTop, c ≤ slopeCost s K q i) :
    LittleO (fun i => roundingError (width (s.params i) (K i)) (q i).coeff)
      (fun i => (s.params i).r * (q i).scale^2) := by
  intro e he
  obtain ⟨C, hC, hF⟩ := long_facts h
  set θ := min (1/12) (e / 96) with hθdef
  set ε := min (1/2) (e / 16) with hεdef
  set κ := min 1 (e / 4) with hκdef
  have hθ : 0 < θ := by positivity
  have hθ₁ : θ ≤ 1/12 := min_le_left _ _
  have hθ₂ : θ ≤ e / 96 := min_le_right _ _
  have hε : 0 < ε := by positivity
  have hε₁ : ε ≤ 1/2 := min_le_left _ _
  have hε₂ : ε ≤ e / 16 := min_le_right _ _
  have hκ : 0 < κ := by positivity
  have hκ₁ : κ ≤ 1 := min_le_left _ _
  have hκ₂ : κ ≤ e / 4 := min_le_right _ _
  set η := min (θ / 400) (κ * c / (c + 1)) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨z, hz⟩ := h33 s K q h ⟨c, hc, hslope⟩ ε hε (by linarith) η hη
  filter_upwards [hz, hslope, hF (min (θ^2 / 6) (θ * ε / (6 * (1 + 2 * C)))) (by positivity),
    (rates_agree h hc hslope).eventually (gt_mem_nhds (show (1 : ℝ) < 1 + θ/2 by linarith))]
    with i hz hsl hF hratio
  have hr := hF.r_pos
  have hgain := full_gain hε (by linarith) hθ (by linarith) hC hF
    (hz.1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le))
    ((div_le_iff₀ hF.beta_pos).mp hratio.le)
  have hup := hgain.trans hz.2
  set b := Split.pure (s.params i) (K i)
  set y := signedCoeff b.m (q i).coeff
  set G := ∑ x, y x * fullTilt ε (y x)
  set V := ((s.params i).r : ℝ) * (q i).scale^2 with hV
  have hV0 : 0 < V := mul_pos hr (pow_pos hF.scale_pos 2)
  have hsc : slopeCost s K q i = b.α * (q i).scale^2 := rfl
  have hηc : η * (1 + slopeCost s K q i) ≤ κ * slopeCost s K q i := by
    have h1 : η * (c + 1) ≤ κ * c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have h2 : η * (1 + slopeCost s K q i) * c ≤ κ * slopeCost s K q i * c := by
      have h3 := mul_le_mul_of_nonneg_right h1 (hc.le.trans hsl)
      have h4 := mul_le_mul_of_nonneg_left hsl hη.le
      linarith
    exact le_of_mul_le_mul_right h2 hc
  have hG : (1 - 6 * θ) * G ≤ (1 + κ) * V := by
    have h1 : (1 - 6 * θ) * b.α / (s.params i).r * G ≤
        (1 + κ) * (b.α * (q i).scale^2) := by rw [← hsc]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hr hF.alpha_pos).le
    have hα' := hF.alpha_pos.ne'
    have e₁ : ((s.params i).r : ℝ) / b.α * ((1 - 6 * θ) * b.α / (s.params i).r * G) =
        (1 - 6 * θ) * G := by
      have := hr.ne'
      change b.α ≠ 0 at hα'
      field_simp
    have e₂ : ((s.params i).r : ℝ) / b.α * ((1 + κ) * (b.α * (q i).scale^2)) = (1 + κ) * V := by
      change b.α ≠ 0 at hα'
      rw [hV]; field_simp
    rwa [e₁, e₂] at h2
  have hG' : G ≤ (1 + κ + 24 * θ) * V := by
    have h1 : (1 + κ) ≤ (1 - 6 * θ) * (1 + κ + 24 * θ) := by nlinarith only [hθ, hθ₁, hκ₁, hκ]
    have h2 : (1 - 6 * θ) * G ≤ (1 - 6 * θ) * ((1 + κ + 24 * θ) * V) := by
      refine hG.trans ?_
      have := mul_le_mul_of_nonneg_right h1 hV0.le
      linarith
    exact le_of_mul_le_mul_left h2 (by linarith)
  have hRE : roundingError b.m (q i).coeff ≤ G - V + 4 * ε * V := by
    have h1 : roundingError b.m (q i).coeff ≤
        ∑ x, (y x * fullTilt ε (y x) - (y x)^2 + 4 * ε * (y x)^2) :=
      sum_le_sum fun x _ => rounding_pointwise (hF.signed_le x) hε.le hε₁
    have h2 : ∑ x, (y x)^2 = V := by
      rw [hV, ← hF.sum_sq]; exact sum_congr rfl fun x _ => signed_sq _ _ _
    rwa [sum_add_distrib, sum_sub_distrib, ← mul_sum, h2] at h1
  rw [abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _), abs_of_pos hV0]
  refine hRE.trans ?_
  have h3 : κ + 24 * θ + 4 * ε ≤ e := by linarith
  have := mul_le_mul_of_nonneg_right h3 hV0.le
  linarith

end WindowLong
