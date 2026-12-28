module

public import Joined.Long.FullRounding

@[expose] public section

/-! §33.4(b) and the conclusion. The marked tilt excludes coefficients below minus one
half when αS² tends to zero. With Lemma 33.5 this gives the rounding statement. -/

open Finset Filter Window LastTools WindowTree
open scoped Topology

namespace WindowLong

/-- The uniform completion rescales the gain of the marks. -/
theorem completed_sum {α : Type*} (M : Finset α) (y p : α → ℝ) (κ : ℝ)
    (hy : ∑ x ∈ M, y x = 0) :
    ∑ x ∈ M, -y x * (p x + (1 - p x) * κ) = (1 - κ) * ∑ x ∈ M, -y x * p x := by
  have : ∀ x ∈ M, -y x * (p x + (1 - p x) * κ) = (1 - κ) * (-y x * p x) - κ * y x :=
    fun x _ => by ring
  rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, ← mul_sum, hy]; ring

/-- The finite marked estimate for either part. -/
theorem marked_gain_bound {a : Parameters} {K : ℕ} {q : PrecisionScore a.n} {C τ ε₀ : ℝ} {z : ℕ}
    (hC : 0 < C) (hF : LongFacts a K q C τ) (hτ : τ ≤ 1/6) (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1/1000)
    (hr2 : 2 ≤ ε₀ * a.r) (hS : C ≤ q.scale^2) (hz : (z : ℝ) ≤ 1/1000 * a.r) (inside : Bool) :
    ε₀ * (∑ x ∈ (if inside then initialSegment a.n (Split.pure a K).m
        else (initialSegment a.n (Split.pure a K).m)ᶜ),
      (adverse (signedCoeff (Split.pure a K).m q.coeff x))^2) ≤
      60 * (a.r * q.scale^2) * rowMean (Split.pure a K) z q.coeff
        (markedInclusion (Split.pure a K) z ⌊ε₀ * a.r⌋₊ inside
          fun x => 1 + 1 / q.scale^2 * (if inside then ((Split.pure a K).K : ℝ)
            else (Split.pure a K).g) *
            adverse (signedCoeff (Split.pure a K).m q.coeff x)) := by
  set b := Split.pure a K with hb
  set y := signedCoeff b.m q.coeff with hy
  have hr := hF.r_pos
  have hrt := hF.r_le
  have hu := hF.u_nonneg
  have hK := hF.K_pos
  have hbK : (b.K : ℝ) = K := rfl
  have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg _
  have hzt : (z : ℝ) ≤ a.t := by linarith
  have hh := holes_cast (a := a) hzt
  have hh' := repeats_cast (a := a) (z := z) (by linarith)
  have hm : (0 : ℝ) < b.m := by rw [hF.m_eq]; positivity
  have hN := hF.N_pos
  have hα : b.α * b.m ≤ 1/6 * b.m :=
    mul_le_mul_of_nonneg_right (by linarith [hF.rates, hF.beta_pos]) hm.le
  have hβ : b.β * b.N ≤ 1/6 * b.N :=
    mul_le_mul_of_nonneg_right (by linarith [hF.rates, hF.alpha_pos]) hN.le
  rw [hF.alpha_eq] at hα
  rw [hF.beta_eq] at hβ
  have hmEq := hF.m_eq
  have hout := hF.outside_eq
  have hrK : (a.r : ℝ) ≤ a.r * K := le_mul_of_one_le_right hr.le hK
  set k := ⌊ε₀ * (a.r : ℝ)⌋₊ with hk
  have hk₁ : (k : ℝ) ≤ ε₀ * a.r := Nat.floor_le (by positivity)
  have hk₂ : ε₀ * a.r < k + 1 := Nat.lt_floor_add_one _
  have hkr : (k : ℝ) ≤ 1/1000 * a.r := hk₁.trans (mul_le_mul_of_nonneg_right hε₁ hr.le)
  obtain ⟨l, hl⟩ : ∃ l, k = l + 1 := Nat.exists_eq_succ_of_ne_zero (by
    intro h; rw [h] at hk₂; push_cast at hk₂; linarith)
  have hlk : (l : ℝ) + 1 = k := by rw [hl]; push_cast; ring
  have hrg : (a.r : ℝ) * (K / 3) ≤ a.r * b.g := mul_le_mul_of_nonneg_left hF.g_ge hr.le
  have hIcard : (initialSegment a.n b.m).card = b.m := card_initialSegment hF.m_le
  have hOcard : ((initialSegment a.n b.m)ᶜ).card = b.N := by
    rw [card_compl, Fintype.card_fin, hIcard]; rfl
  have hsq (M : Finset (Fin a.n)) : ∑ x ∈ M, (y x)^2 ≤ a.r * q.scale^2 := by
    rw [← hF.sum_sq]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ M) fun _ _ _ => sq_nonneg _).trans_eq ?_
    exact sum_congr rfl fun x _ => signed_sq _ _ _
  have hV : 0 < q.scale^2 := pow_pos hF.scale_pos 2
  have hyI := sum_signed_in _ hF.sum_in
  have hyO := sum_signed_out _ hF.sum_out
  have hrow (π : Fin a.n → ℝ) := row_mean_eq b z q.coeff π hF.sum_in hF.sum_out
    (by rw [hout, hh']; ring) (by rw [hh']; linarith)
  have hsmall (g M : ℝ) (hg : 1/3 ≤ g) (hM : a.r * g ≤ 2 * M) :
      ((l : ℝ) + 1) * (1 + 1 / q.scale^2 * g * C) ≤ M / 12 := by
    have h1 : 1 / q.scale^2 * g * C ≤ g := by
      have : 1 / q.scale^2 * g * C = g * (C / q.scale^2) := by ring
      rw [this]
      exact mul_le_of_le_one_right (by linarith) ((div_le_one hV).mpr hS)
    have h0 : 0 ≤ (a.r : ℝ) * g := mul_nonneg hr.le (by linarith)
    calc _ ≤ (1/1000 * (a.r : ℝ)) * (3 * g + g) := by
          rw [hlk]
          exact mul_le_mul hkr (by linarith) (by positivity) (by positivity)
      _ ≤ _ := by linarith
  cases inside
  · simp only [Bool.false_eq_true, ite_false]
    have hNk : (0 : ℝ) < b.N - k := by linarith
    have hNh : (0 : ℝ) < b.N - repeats a z := by rw [hh']; linarith
    have hgain := marked_part_gain (initialSegment a.n b.m)ᶜ y l (C := C) (ε₀ := ε₀)
      (g := (b.g : ℝ)) (mult := (b.N - repeats a z - z) / (b.N - k)) (rows := a.r)
      (V := q.scale^2)
      (card_pos.mp (by rw [hOcard]; exact_mod_cast hN)) hyO
      (fun x _ => by rw [hy, signed_abs]; exact hF.coeff_le x) hr hV
      (by linarith [hF.g_ge]) hε₀ (by rw [hOcard]; linarith) (by rw [hOcard]; linarith)
      (by rw [hOcard, ← hl]; exact_mod_cast (show (k : ℝ) ≤ b.N by linarith))
      (by rw [le_div_iff₀ hNk, hh']; linarith [Nat.cast_nonneg (α := ℝ) k])
      (by linarith) (by rw [hOcard]; exact hsmall _ _ (by linarith [hF.g_ge]) (by linarith))
      (hsq _)
    refine hgain.trans_eq ?_
    congr 1
    rw [hrow]
    have e₁ : ∑ x ∈ initialSegment a.n b.m, -signedCoeff b.m q.coeff x *
        markedInclusion b z k false (fun x => 1 + 1 / q.scale^2 * (b.g : ℝ) *
          adverse (signedCoeff b.m q.coeff x)) x = 0 := by
      have : ∀ x ∈ initialSegment a.n b.m, -signedCoeff b.m q.coeff x *
          markedInclusion b z k false (fun x => 1 + 1 / q.scale^2 * (b.g : ℝ) *
            adverse (signedCoeff b.m q.coeff x)) x =
          -((holes a z : ℝ) / b.m) * signedCoeff b.m q.coeff x := by
        intro x hx
        simp only [markedInclusion, ite_eq_left hx, Bool.false_eq_true, ite_false]; ring
      rw [sum_congr rfl this, ← mul_sum, hyI, mul_zero]
    rw [e₁, mul_zero, zero_add]
    have e₂ : ∑ x ∈ (initialSegment a.n b.m)ᶜ, -signedCoeff b.m q.coeff x *
        markedInclusion b z k false (fun x => 1 + 1 / q.scale^2 * (b.g : ℝ) *
          adverse (signedCoeff b.m q.coeff x)) x =
        (1 - ((repeats a z : ℝ) - k) / (b.N - k)) *
          ∑ x ∈ (initialSegment a.n b.m)ᶜ, -signedCoeff b.m q.coeff x *
            wincl (initialSegment a.n b.m)ᶜ (fun x => 1 + 1 / q.scale^2 * (b.g : ℝ) *
              adverse (signedCoeff b.m q.coeff x)) k {x} := by
      rw [← completed_sum _ _ _ _ hyO]
      refine sum_congr rfl fun x hx => ?_
      have hx' : x ∉ initialSegment a.n b.m := mem_compl.mp hx
      simp only [markedInclusion, ite_eq_right hx', Bool.false_eq_true, ite_false]
      rfl
    rw [e₂, ← mul_assoc]
    unfold markedGain
    rw [← hl]
    congr 1
    have h1 := hNk.ne'
    have h2 := hNh.ne'
    field_simp
    ring
  · simp only [ite_true]
    have hmk : (0 : ℝ) < b.m - k := by linarith
    have hmh : (0 : ℝ) < b.m - holes a z := by rw [hh]; linarith
    have hs₁ := hsmall b.K b.m (by rw [hbK]; linarith) (by rw [hbK]; linarith)
    have hgain := marked_part_gain (initialSegment a.n b.m) y l (C := C) (ε₀ := ε₀)
      (g := (b.K : ℝ)) (mult := a.r * b.K / (b.m - k)) (rows := a.r) (V := q.scale^2)
      (card_pos.mp (by rw [hIcard]; exact_mod_cast hm)) hyI
      (fun x _ => by rw [hy, signed_abs]; exact hF.coeff_le x) hr hV
      (by rw [hbK]; linarith) hε₀ (by rw [hIcard, hbK]; linarith) (by rw [hIcard, hbK]; linarith)
      (by rw [hIcard, ← hl]; exact_mod_cast (show (k : ℝ) ≤ b.m by linarith))
      (by rw [le_div_iff₀ hmk, hbK]; linarith [Nat.cast_nonneg (α := ℝ) k])
      (by linarith) (by rw [hIcard]; exact hs₁) (hsq _)
    refine hgain.trans_eq ?_
    congr 1
    rw [hrow]
    have e₁ : ∑ x ∈ (initialSegment a.n b.m)ᶜ, -signedCoeff b.m q.coeff x *
        markedInclusion b z k true (fun x => 1 + 1 / q.scale^2 * (b.K : ℝ) *
          adverse (signedCoeff b.m q.coeff x)) x = 0 := by
      have : ∀ x ∈ (initialSegment a.n b.m)ᶜ, -signedCoeff b.m q.coeff x *
          markedInclusion b z k true (fun x => 1 + 1 / q.scale^2 * (b.K : ℝ) *
            adverse (signedCoeff b.m q.coeff x)) x =
          -((repeats a z : ℝ) / b.N) * signedCoeff b.m q.coeff x := by
        intro x hx
        simp only [markedInclusion, ite_eq_right (mem_compl.mp hx), ite_true]; ring
      rw [sum_congr rfl this, ← mul_sum, hyO, mul_zero]
    rw [e₁, mul_zero, add_zero]
    have e₂ : ∑ x ∈ initialSegment a.n b.m, -signedCoeff b.m q.coeff x *
        markedInclusion b z k true (fun x => 1 + 1 / q.scale^2 * (b.K : ℝ) *
          adverse (signedCoeff b.m q.coeff x)) x =
        (1 - ((holes a z : ℝ) - k) / (b.m - k)) *
          ∑ x ∈ initialSegment a.n b.m, -signedCoeff b.m q.coeff x *
            wincl (initialSegment a.n b.m) (fun x => 1 + 1 / q.scale^2 * (b.K : ℝ) *
              adverse (signedCoeff b.m q.coeff x)) k {x} := by
      rw [← completed_sum _ _ _ _ hyI]
      refine sum_congr rfl fun x hx => ?_
      have hx' : x ∈ initialSegment a.n b.m := hx
      simp only [markedInclusion, ite_eq_left hx', ite_true]
      rfl
    rw [e₂, ← mul_assoc]
    unfold markedGain
    rw [← hl]
    congr 1
    have h1 := hmk.ne'
    have h2 := hmh.ne'
    field_simp
    ring

/-- §33.4(b): the coefficients below minus one half are negligible in square. -/
theorem adverse_negligible {δ₀ : ℝ} (h33 : Stmt_33_3_marked δ₀) {s : Sequence} {K : ℕ → ℕ}
    {q : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K q)
    (hslope : Tendsto (slopeCost s K q) atTop (𝓝 0)) (inside : Bool) (e : ℝ) (he : 0 < e) :
    ∀ᶠ i in atTop, ∑ x ∈ (if inside then
        initialSegment (s.params i).n (width (s.params i) (K i))
        else (initialSegment (s.params i).n (width (s.params i) (K i)))ᶜ),
      (adverse (signedCoeff (width (s.params i) (K i)) (q i).coeff x))^2 ≤
      e * ((s.params i).r * (q i).scale^2) := by
  obtain ⟨C, hC, hF⟩ := long_facts h
  set η := min (1/1000) (e / 180000)
  have hη : 0 < η := by positivity
  have hη₁ : η ≤ 1/1000 := min_le_left _ _
  have hη₂ : η ≤ e / 180000 := min_le_right _ _
  obtain ⟨z, hz⟩ := h33 s K q h hslope (1/1000) (by norm_num) le_rfl inside η hη
  have hrT : Tendsto (fun i => ((s.params i).r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.1.2.1
  have hST := long_scale_tendsto h.1 h.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1
  filter_upwards [hz, hF (1/6) (by norm_num), hrT.eventually_ge_atTop 2000,
    ((tendsto_pow_atTop two_ne_zero).comp hST).eventually_ge_atTop C,
    hslope.eventually (gt_mem_nhds hη)] with i hz hF hr2 hS hsl
  have hr := hF.r_pos
  have hgain := marked_gain_bound hC hF le_rfl (by norm_num : (0 : ℝ) < 1/1000) le_rfl
    (by linarith) hS (hz.1.trans (mul_le_mul_of_nonneg_right hη₁ hr.le)) inside
  have hV : 0 ≤ ((s.params i).r : ℝ) * (q i).scale^2 := by positivity
  have h2 := hgain.trans (mul_le_mul_of_nonneg_left hz.2 (by linarith))
  have hsm : slopeCost s K q i + η * (1 + slopeCost s K q i) ≤ e / 60000 := by
    have : η * slopeCost s K q i ≤ 1 * slopeCost s K q i := by
      have : 0 ≤ slopeCost s K q i := mul_nonneg hF.alpha_pos.le (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right (by linarith) this
    linarith
  have h3 := h2.trans (mul_le_mul_of_nonneg_left hsm (by linarith))
  change 1/1000 * _ ≤ _ at h3
  have h4 : ∀ A V : ℝ, 1/1000 * A ≤ 60 * V * (e / 60000) → A ≤ e * V := fun A V h => by linarith
  exact h4 _ _ h3

theorem round_sq_le (v : ℝ) (n : ℤ) (hv : |v| ≤ 1/2) : v^2 ≤ (v - n)^2 := by
  by_cases hn : n = 0
  · simp [hn]
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have h2 : |v| ≤ |v - n| := by
      have := abs_sub_abs_le_abs_sub (n : ℝ) v
      rw [abs_sub_comm] at this
      linarith
    exact sq_le_sq.mpr h2

/-- The two error terms bound the rounding error pointwise. -/
theorem rounding_split {n : ℕ} (m : ℕ) (c : Fin n → ℝ) (h : ∀ x, signedCoeff m c x ≤ 1) :
    roundingError m c ≤ ∑ x, (c x - round (c x))^2 +
      ∑ x, (adverse (signedCoeff m c x))^2 := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  set y := signedCoeff m c x with hy
  have hdist (k : ℤ) (hk : |y - k| ≤ 1/2) : (y - k)^2 ≤ (c x - round (c x))^2 := by
    by_cases hx : x.val < m
    · have : y = c x := ite_eq_left hx
      have h1 := round_sq_le (y - k) (round (c x) - k) hk
      push_cast at h1
      rw [this] at h1 ⊢
      calc _ ≤ _ := h1
        _ = _ := by ring
    · have : y = -c x := ite_eq_right hx
      have h1 := round_sq_le (y - k) (-round (c x) - k) hk
      push_cast at h1
      rw [this] at h1 ⊢
      calc _ ≤ _ := h1
        _ = _ := by ring
  have hy1 : y ≤ 1 := h x
  by_cases h1 : 1/2 < y
  · have := hdist 1 (by push_cast; rw [abs_le]; constructor <;> linarith)
    push_cast at this
    rw [ite_eq_left h1]
    linarith [sq_nonneg (adverse y)]
  · rw [ite_eq_right h1, sub_zero]
    by_cases h2 : y ≤ -(1/2)
    · have : adverse y = -y := ite_eq_left h2
      rw [this]
      nlinarith only [sq_nonneg (c x - round (c x))]
    · have := hdist 0 (by push_cast; rw [abs_le]; constructor <;> linarith)
      push_cast at this
      rw [sub_zero] at this
      linarith [sq_nonneg (adverse y)]

theorem marked_rounding {δ₀ : ℝ} (h33 : Stmt_33_3_marked δ₀) (h5 : Stmt_33_5 δ₀) {s : Sequence}
    {K : ℕ → ℕ} {q : (i : ℕ) → PrecisionScore (s.params i).n}
    (h : LongCounterexample δ₀ s K q) (hslope : Tendsto (slopeCost s K q) atTop (𝓝 0)) :
    LittleO (fun i => roundingError (width (s.params i) (K i)) (q i).coeff)
      (fun i => (s.params i).r * (q i).scale^2) := by
  intro e he
  obtain ⟨C, -, hF⟩ := long_facts h
  filter_upwards [hF 1 one_pos, h5 s K q h hslope (e/3) (by positivity),
    adverse_negligible h33 h hslope true (e/3) (by positivity),
    adverse_negligible h33 h hslope false (e/3) (by positivity)] with i hF h₁ h₂ h₃
  have hV : 0 ≤ ((s.params i).r : ℝ) * (q i).scale^2 := by have := hF.r_pos; positivity
  rw [abs_of_nonneg hV] at h₁ ⊢
  rw [abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)] at h₁ ⊢
  refine (rounding_split _ _ hF.signed_le).trans ?_
  rw [← sum_add_sum_compl (initialSegment (s.params i).n (width (s.params i) (K i)))
    (fun x => (adverse (signedCoeff (width (s.params i) (K i)) (q i).coeff x))^2)]
  simp only [ite_true, Bool.false_eq_true, ite_false] at h₂ h₃
  linarith

/-- §33.4: the rounding statement from 33.3 and 33.5. -/
theorem rounding_of_mean_bounds {δ₀ : ℝ} (hfull : Stmt_33_3_full δ₀)
    (hmark : Stmt_33_3_marked δ₀) (h5 : Stmt_33_5 δ₀) : Stmt_rounding δ₀ := by
  intro s K hs hm hCase hDiff hLoc hClose q hq hMin hL hBad
  have h : LongCounterexample δ₀ s K q :=
    ⟨hs, hm, hCase, hDiff, hLoc, hClose, hq, hMin, hL, hBad⟩
  by_cases hc : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ slopeCost s K q i
  · obtain ⟨c, hc, hslope⟩ := hc
    exact ⟨id, strictMono_id, full_rounding hfull h hc hslope⟩
  · obtain ⟨C, -, hF⟩ := long_facts h
    have hfreq (n : ℕ) : ∃ᶠ i in atTop, slopeCost s K q i < 1 / ((n : ℝ) + 1) ∧
        0 ≤ slopeCost s K q i := by
      have h1 : ∃ᶠ i in atTop, slopeCost s K q i < 1 / ((n : ℝ) + 1) := by
        intro hn
        exact hc ⟨1 / ((n : ℝ) + 1), by positivity, hn.mono fun i hi => not_lt.mp hi⟩
      exact h1.and_eventually ((hF 1 one_pos).mono fun i hi =>
        mul_nonneg hi.alpha_pos.le (sq_nonneg _))
    obtain ⟨φ, hφ, hsmall⟩ := extraction_forall_of_frequently hfreq
    refine ⟨φ, hφ, ?_⟩
    have h' : LongCounterexample δ₀ (s.subseq φ) (K ∘ φ) (fun i => q (φ i)) :=
      ⟨Sequence.base_subseq hs hφ, Sequence.maximum_subseq hm φ, locationCase_subseq hCase hφ,
        Sequence.diffuse_subseq hDiff hφ, LocationWidths.subseq hLoc hφ, RelClose.subseq hClose hφ,
        PrecisionBound.subseq hq hφ, MinimalWidth.subseq hMin hφ, hφ.tendsto_atTop.eventually hL,
        fun i => hBad (φ i)⟩
    have hs' : Tendsto (fun n => slopeCost s K q (φ n)) atTop (𝓝 0) := squeeze_zero (fun n => (hsmall n).2)
      (fun n => (hsmall n).1.le) tendsto_one_div_add_atTop_nhds_zero_nat
    exact marked_rounding (s := s.subseq φ) (K := K ∘ φ) (q := fun i => q (φ i)) hmark h5 h' hs'

/-- Theorem X2 from Proposition 33.3 at the two tilts and Lemma 33.5. -/
theorem X2_of_mean_bounds {δ₀ : ℝ} (hδ : 0 < δ₀) (hδ' : δ₀ ≤ 1/20)
    (hfull : Stmt_33_3_full δ₀) (hmark : Stmt_33_3_marked δ₀) (h5 : Stmt_33_5 δ₀) :
    Stmt_X2 δ₀ :=
  X2_of_rounding hδ hδ' (rounding_of_mean_bounds hfull hmark h5)

end WindowLong
