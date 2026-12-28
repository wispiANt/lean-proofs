module

public import Joined.LastTools.PosPart
public import Joined.LastTools.SlicePair

@[expose] public section

/-!
# Normal approximation on the slice: Lemma 20 (a) and Lemma 21 (b)
-/

open Finset

set_option linter.unusedSectionVars false

namespace LastTools

variable {α : Type*} [DecidableEq α] {M : Finset α} {k : ℕ}

/-- The conditional quadratic variation is concentrated. -/
theorem smean_sV_sub_sq (hk0 : 0 < k) (hk : k < M.card) {c : α → ℝ} (hc : ∑ x ∈ M, c x = 0) :
    smean M k (fun X => (sV M k c X - vfac M k * ∑ x ∈ M, c x ^ 2) ^ 2) ≤
      vfac M k * (1 / 2 * ∑ x ∈ M, c x ^ 4 + 12 * ((∑ x ∈ M, c x ^ 2) / M.card) ^ 2) := by
  set N2 : ℝ := ∑ x ∈ M, c x ^ 2 with hN2
  have h4 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have h5 : (k : ℝ) + 1 ≤ M.card := by exact_mod_cast hk
  have hM0 : (0 : ℝ) < M.card := by linarith
  have hM1 : (0 : ℝ) < (M.card : ℝ) - 1 := by linarith
  have hv := vfac_pos hk0 hk
  set D : ℝ := vfac M k * N2 with hD
  have hvar : smean M k (fun X => (∑ x ∈ X, c x) ^ 2) = D := smean_sq' hk.le hc
  set a : α → ℝ := fun x => c x ^ 2 - N2 / M.card with ha
  have ha0 : ∑ x ∈ M, a x = 0 := by
    simp only [ha, sum_sub_distrib, sum_const, nsmul_eq_mul]; rw [← hN2]; field_simp; ring
  have ha2 : ∑ x ∈ M, a x ^ 2 ≤ ∑ x ∈ M, c x ^ 4 := by
    have e : ∑ x ∈ M, a x ^ 2 = ∑ x ∈ M, c x ^ 4 - N2 ^ 2 / M.card := by
      have : ∀ x ∈ M, a x ^ 2 = c x ^ 4 - 2 * (N2 / M.card) * c x ^ 2 + (N2 / M.card) ^ 2 :=
        fun x _ => by simp only [ha]; ring
      rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← hN2, sum_const,
        nsmul_eq_mul]
      field_simp; ring
    rw [e]; have : 0 ≤ N2 ^ 2 / M.card := by positivity
    linarith
  have hvara := smean_sq' hk.le ha0
  have h4m := smean_pow_four hk0 hk hc
  have e1 : smean M k (fun X => ((∑ x ∈ X, c x) ^ 2 - D) ^ 2) ≤ 6 * vfac M k * N2 ^ 2 := by
    have : smean M k (fun X => ((∑ x ∈ X, c x) ^ 2 - D) ^ 2) =
        smean M k (fun X => (∑ x ∈ X, c x) ^ 4) - D ^ 2 := by
      have e : ∀ X : Finset α, ((∑ x ∈ X, c x) ^ 2 - D) ^ 2 =
          (∑ x ∈ X, c x) ^ 4 - 2 * D * (∑ x ∈ X, c x) ^ 2 + D ^ 2 := fun X => by ring
      simp only [e]
      rw [smean_add, smean_sub, smean_mul_left, hvar, smean_const hk.le]; ring
    rw [this]; nlinarith [sq_nonneg D]
  have key : ∀ X ⊆ M, X.card = k → (sV M k c X - D) ^ 2 ≤
      1 / 2 * (∑ x ∈ X, a x) ^ 2 + 2 / (M.card : ℝ) ^ 2 * ((∑ x ∈ X, c x) ^ 2 - D) ^ 2 := by
    intro X _ hXk
    have hX : ∑ x ∈ X, a x = ∑ x ∈ X, c x ^ 2 - k * (N2 / M.card) := by
      simp only [ha, sum_sub_distrib, sum_const, nsmul_eq_mul, hXk]
    have e : sV M k c X - D = ((M.card : ℝ) - 2 * k) / (2 * M.card) * ∑ x ∈ X, a x +
        1 / M.card * ((∑ x ∈ X, c x) ^ 2 - D) := by
      rw [hX, sV, ← hN2, hD, vfac]
      field_simp
      ring
    have h6 : (((M.card : ℝ) - 2 * k) / (2 * M.card)) ^ 2 ≤ 1 / 4 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      nlinarith
    have h7 : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := fun u v => by
      nlinarith [sq_nonneg (u - v)]
    rw [e]
    refine (h7 _ _).trans ?_
    rw [mul_pow, mul_pow]
    have := mul_le_mul_of_nonneg_right h6 (sq_nonneg (∑ x ∈ X, a x))
    have e2 : 2 * ((1 / (M.card : ℝ)) ^ 2 * ((∑ x ∈ X, c x) ^ 2 - D) ^ 2) =
        2 / (M.card : ℝ) ^ 2 * ((∑ x ∈ X, c x) ^ 2 - D) ^ 2 := by field_simp
    rw [e2]; linarith
  refine (smean_mono key).trans ?_
  rw [smean_add, smean_mul_left, smean_mul_left, hvara]
  have h8 : 2 / (M.card : ℝ) ^ 2 * smean M k (fun X => ((∑ x ∈ X, c x) ^ 2 - D) ^ 2) ≤
      2 / (M.card : ℝ) ^ 2 * (6 * vfac M k * N2 ^ 2) :=
    mul_le_mul_of_nonneg_left e1 (by positivity)
  have h9 := mul_le_mul_of_nonneg_left ha2 hv.le
  have e3 : 2 / (M.card : ℝ) ^ 2 * (6 * vfac M k * N2 ^ 2) =
      vfac M k * (12 * (N2 / M.card) ^ 2) := by field_simp; ring
  rw [e3] at h8
  linarith

/-- Third moment of the exchange step. -/
theorem sum_trip_cube (hk0 : 0 < k) (hk : k < M.card) (c : α → ℝ) {s : ℝ} (hs : 0 < s) :
    ∑ T ∈ trip M k, tripW M k * |(∑ x ∈ T.1, c x) / s -
        (∑ x ∈ insert T.2.2 (T.1.erase T.2.1), c x) / s| ^ 3 ≤
      2 * slam M k * (4 * vfac M k * (∑ x ∈ M, |c x| ^ 3) / s ^ 3) := by
  have h4 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have h5 : (k : ℝ) + 1 ≤ M.card := by exact_mod_cast hk
  have hM0 : (0 : ℝ) < M.card := by linarith
  have hM1 : (0 : ℝ) < (M.card : ℝ) - 1 := by linarith
  have hMk : (0 : ℝ) < (M.card : ℝ) - k := by linarith
  have h6 : (0 : ℝ) < M.card.choose k := by exact_mod_cast Nat.choose_pos hk.le
  set C3 : ℝ := ∑ x ∈ M, |c x| ^ 3 with hC3
  have hC0 : 0 ≤ C3 := sum_nonneg fun _ _ => by positivity
  have hw : 0 < tripW M k := by unfold tripW; positivity
  have hcub : ∀ a b : ℝ, |a - b| ^ 3 ≤ 4 * (|a| ^ 3 + |b| ^ 3) := by
    intro a b
    have h1 : |a - b| ^ 3 ≤ (|a| + |b|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (abs_sub a b) 3
    have : 4 * (|a| ^ 3 + |b| ^ 3) - (|a| + |b|) ^ 3 = 3 * (|a| + |b|) * (|a| - |b|) ^ 2 := by ring
    nlinarith [mul_nonneg (add_nonneg (abs_nonneg a) (abs_nonneg b)) (sq_nonneg (|a| - |b|))]
  have h1 : ∑ T ∈ trip M k, tripW M k * |(∑ x ∈ T.1, c x) / s -
        (∑ x ∈ insert T.2.2 (T.1.erase T.2.1), c x) / s| ^ 3 ≤
      ∑ T ∈ trip M k, tripW M k * (4 / s ^ 3 * (|c T.2.1| ^ 3 + |c T.2.2| ^ 3)) := by
    refine sum_le_sum fun T hT => mul_le_mul_of_nonneg_left ?_ hw.le
    obtain ⟨_, h1, _, h2⟩ := mem_trip.1 hT
    rw [sum_exch h1 h2, show (∑ x ∈ T.1, c x) / s - (∑ x ∈ T.1, c x - (c T.2.1 - c T.2.2)) / s =
      (c T.2.1 - c T.2.2) / s by ring, abs_div, abs_of_pos hs, div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hcub _ _) (by positivity)
  refine h1.trans ?_
  rw [sum_trip fun X x y => tripW M k * (4 / s ^ 3 * (|c x| ^ 3 + |c y| ^ 3))]
  have h2 : ∑ X ∈ M.powersetCard k, ∑ x ∈ X, ∑ y ∈ M \ X,
      tripW M k * (4 / s ^ 3 * (|c x| ^ 3 + |c y| ^ 3)) =
      smean M k (fun X => 4 / s ^ 3 * ((1 / k - 1 / (M.card - k)) * ∑ x ∈ X, |c x| ^ 3 +
        1 / (M.card - k) * C3)) := by
    rw [smean_eq, sum_div]
    refine sum_congr rfl fun X hX => ?_
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hX
    have h3 : ((M \ X).card : ℝ) = (M.card : ℝ) - k := by
      rw [card_sdiff_of_subset h1, h2, Nat.cast_sub hk.le]
    have h8 : ∑ y ∈ M \ X, |c y| ^ 3 = C3 - ∑ x ∈ X, |c x| ^ 3 := by
      have := sum_sdiff (f := fun x => |c x| ^ 3) h1; linarith
    simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, h3, h2, h8]
    rw [tripW]
    field_simp
    ring
  rw [h2, smean_mul_left, smean_add, smean_mul_left, smean_linear hk.le, smean_const hk.le, ← hC3]
  have e : 4 / s ^ 3 * ((1 / (k : ℝ) - 1 / (M.card - k)) * ((k : ℝ) / M.card * C3) +
      1 / (M.card - k) * C3) = 8 * C3 / s ^ 3 / M.card := by
    field_simp; ring
  have e2 : 2 * slam M k * (4 * vfac M k * C3 / s ^ 3) = 8 * C3 / s ^ 3 / (M.card - 1) := by
    rw [slam, vfac]; field_simp; ring
  rw [e, e2]
  exact div_le_div_of_nonneg_left (by positivity) hM1 (by linarith)

/-- The data of Lemma K for `c(X)/s`, `s² = Var c(X)`, `‖c‖ = 1`. -/
lemma slice_data (hk0 : 0 < k) (hk : k < M.card) {c : α → ℝ} (hc : ∑ x ∈ M, c x = 0)
    (hc2 : ∑ x ∈ M, c x ^ 2 = 1) {γ : ℝ} (hγ : ∀ x ∈ M, |c x| ≤ γ) (hγs : γ ≤ 1 / 20) :
    ∑ T ∈ trip M k, tripW M k * ((∑ x ∈ T.1, c x) / √(vfac M k)) ^ 2 = 1 ∧
    (∀ T ∈ trip M k, |(∑ x ∈ T.1, c x) / √(vfac M k) -
      (∑ x ∈ insert T.2.2 (T.1.erase T.2.1), c x) / √(vfac M k)| ≤ 2 * (γ / √(vfac M k))) ∧
    ∑ T ∈ trip M k, tripW M k * (sV M k c T.1 / √(vfac M k) ^ 2 - 1) ^ 2 ≤
      (3 / 4 * (γ / √(vfac M k))) ^ 2 := by
  have hv := vfac_pos hk0 hk
  have hs := Real.sqrt_pos.2 hv
  have hs2 : √(vfac M k) ^ 2 = vfac M k := Real.sq_sqrt hv.le
  have hM0 : (0 : ℝ) < M.card := by exact_mod_cast (by omega : 0 < M.card)
  obtain ⟨x₀, hx₀⟩ := card_pos.1 (by omega : 0 < M.card)
  have hγ0 : 0 ≤ γ := (abs_nonneg _).trans (hγ x₀ hx₀)
  refine ⟨?_, fun T hT => ?_, ?_⟩
  · rw [sum_trip_fst hk0 hk (fun X => ((∑ x ∈ X, c x) / √(vfac M k)) ^ 2)]
    have : smean M k (fun X => ((∑ x ∈ X, c x) / √(vfac M k)) ^ 2) =
        smean M k (fun X => 1 / vfac M k * (∑ x ∈ X, c x) ^ 2) :=
      smean_congr fun X _ _ => by rw [div_pow, hs2]; ring
    rw [this, smean_mul_left, smean_sq' hk.le hc, hc2]
    field_simp
  · obtain ⟨⟨h0, _⟩, h1, h3, h2⟩ := mem_trip.1 hT
    rw [sum_exch h1 h2, show (∑ x ∈ T.1, c x) / √(vfac M k) -
      (∑ x ∈ T.1, c x - (c T.2.1 - c T.2.2)) / √(vfac M k) =
      (c T.2.1 - c T.2.2) / √(vfac M k) by ring, abs_div, abs_of_pos hs, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hs.le
    linarith [hγ _ (h0 h1), hγ _ h3]
  · rw [sum_trip_fst hk0 hk (fun X => (sV M k c X / √(vfac M k) ^ 2 - 1) ^ 2)]
    have : smean M k (fun X => (sV M k c X / √(vfac M k) ^ 2 - 1) ^ 2) =
        smean M k (fun X => 1 / vfac M k ^ 2 * (sV M k c X - vfac M k * ∑ x ∈ M, c x ^ 2) ^ 2) :=
      smean_congr fun X _ _ => by rw [hs2, hc2]; field_simp
    rw [this, smean_mul_left]
    have h1 := smean_sV_sub_sq hk0 hk hc
    rw [hc2] at h1
    have h2 : ∑ x ∈ M, c x ^ 4 ≤ γ ^ 2 := by
      calc _ ≤ ∑ x ∈ M, γ ^ 2 * c x ^ 2 := sum_le_sum fun x hx => by
            have : c x ^ 2 ≤ γ ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hγ x hx) 2
            nlinarith [sq_nonneg (c x)]
        _ = _ := by rw [← mul_sum, hc2, mul_one]
    have h3 : 1 / (M.card : ℝ) ≤ γ ^ 2 := by
      rw [div_le_iff₀ hM0]
      calc (1 : ℝ) = ∑ x ∈ M, c x ^ 2 := hc2.symm
        _ ≤ ∑ _x ∈ M, γ ^ 2 := sum_le_sum fun x hx => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hγ x hx) 2
        _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
    have h4 : (1 / (M.card : ℝ)) ^ 2 ≤ (γ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    have h5 : γ ^ 2 ≤ 1 / 400 := by nlinarith
    have h6 : 1 / 2 * ∑ x ∈ M, c x ^ 4 + 12 * (1 / (M.card : ℝ)) ^ 2 ≤ 9 / 16 * γ ^ 2 := by
      nlinarith [sq_nonneg γ]
    rw [hc2]
    refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h6 hv.le))
      (by positivity)).trans (le_of_eq ?_)
    rw [mul_pow, div_pow, div_pow, hs2]; field_simp; norm_num; try ring

lemma vfac_ge (hk0 : 0 < k) (hk : k < M.card) :
    (k : ℝ) / M.card * (1 - k / M.card) ≤ vfac M k := by
  have h4 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have h5 : (k : ℝ) + 1 ≤ M.card := by exact_mod_cast hk
  have hM0 : (0 : ℝ) < M.card := by linarith
  have hM1 : (0 : ℝ) < (M.card : ℝ) - 1 := by linarith
  have e : (k : ℝ) / M.card * (1 - k / M.card) = k * (M.card - k) / (M.card * M.card) := by
    field_simp
  rw [e, vfac]
  exact div_le_div_of_nonneg_left (mul_nonneg (by linarith) (by linarith)) (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith) hM0.le)

lemma sprob_eq_trip (hk0 : 0 < k) (hk : k < M.card) (P : Finset α → Prop) [DecidablePred P] :
    ∑ T ∈ trip M k, tripW M k * (if P T.1 then 1 else 0) = sprob M k P := by
  rw [sum_trip_fst hk0 hk (fun X => if P X then 1 else 0), sprob]
  exact smean_congr fun X _ _ => by split_ifs <;> rfl

/-- **Lemma 20 (a).** Normal approximation with a rate for a sum over a uniform `k`-subset. `‖c‖ = 1`,
`γ` bounds `|c|`, `√(vfac M k)` is the standard deviation of `c(X)`. -/
theorem slice_kolmogorov (hk0 : 0 < k) (hk : k < M.card) {c : α → ℝ} (hc : ∑ x ∈ M, c x = 0)
    (hc2 : ∑ x ∈ M, c x ^ 2 = 1) {γ : ℝ} (hγ : ∀ x ∈ M, |c x| ≤ γ) (z : ℝ) :
    |sprob M k (fun X => ∑ x ∈ X, c x ≤ √(vfac M k) * z) - Phi z| ≤
      10 * γ / √((k : ℝ) / M.card * (1 - k / M.card)) := by
  have hv := vfac_pos hk0 hk
  have hs := Real.sqrt_pos.2 hv
  have hM0 : (0 : ℝ) < M.card := by exact_mod_cast (by omega : 0 < M.card)
  have hp0 : (0 : ℝ) < (k : ℝ) / M.card := div_pos (by exact_mod_cast hk0) hM0
  have hp1 : (k : ℝ) / M.card < 1 := (div_lt_one hM0).2 (by exact_mod_cast hk)
  set P : ℝ := (k : ℝ) / M.card * (1 - k / M.card) with hP
  have hP0 : 0 < P := mul_pos hp0 (by linarith)
  have hP1 : P ≤ 1 / 4 := by rw [hP]; nlinarith [sq_nonneg ((k : ℝ) / M.card - 1 / 2)]
  have hsP := Real.sqrt_pos.2 hP0
  have hsP1 : √P ≤ 1 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  obtain ⟨x₀, hx₀⟩ := card_pos.1 (by omega : 0 < M.card)
  have hγ0 : 0 ≤ γ := (abs_nonneg _).trans (hγ x₀ hx₀)
  rcases le_or_gt 1 (10 * γ / √P) with h | h
  · refine le_trans ?_ h
    have h1 := sprob_nonneg (M := M) k (fun X => ∑ x ∈ X, c x ≤ √(vfac M k) * z)
    have h2 := sprob_le_one hk.le (fun X => ∑ x ∈ X, c x ≤ √(vfac M k) * z)
    rw [abs_le]; constructor <;> linarith [Phi_nonneg z, Phi_lt_one z]
  rw [div_lt_one hsP] at h
  obtain ⟨d1, d2, d3⟩ := slice_data hk0 hk hc hc2 hγ (by linarith)
  set u : ℝ := γ / √(vfac M k) with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ γ / √P :=
    div_le_div_of_nonneg_left hγ0 hsP (Real.sqrt_le_sqrt (vfac_ge hk0 hk))
  have hu2 : u ≤ 1 / 10 := hu1.trans (by rw [div_le_iff₀ hsP]; linarith)
  have h1 := (exPair hk0 hk hc (√(vfac M k))).kolmogorov d1 d2 (by positivity) d3 z
  have e : ∑ T ∈ trip M k, tripW M k *
      (if (∑ x ∈ T.1, c x) / √(vfac M k) ≤ z then 1 else 0) =
      sprob M k (fun X => ∑ x ∈ X, c x ≤ √(vfac M k) * z) := by
    rw [← sprob_eq_trip hk0 hk]
    refine sum_congr rfl fun T _ => ?_
    simp only [div_le_iff₀' hs]
  rw [e] at h1
  refine h1.trans ?_
  have e2 : 10 * γ / √P = 10 * (γ / √P) := by ring
  rw [e2]; nlinarith

/-- **Lemma 20 (a)**, small ball form. -/
theorem slice_small_ball (hk0 : 0 < k) (hk : k < M.card) {c : α → ℝ} (hc : ∑ x ∈ M, c x = 0)
    (hc2 : ∑ x ∈ M, c x ^ 2 = 1) {γ : ℝ} (hγ : ∀ x ∈ M, |c x| ≤ γ) {a b : ℝ} (hab : a ≤ b) :
    sprob M k (fun X => √(vfac M k) * a ≤ ∑ x ∈ X, c x ∧ ∑ x ∈ X, c x ≤ √(vfac M k) * b) ≤
      (b - a) / 2 + 10 * γ / √((k : ℝ) / M.card * (1 - k / M.card)) := by
  have hv := vfac_pos hk0 hk
  have hs := Real.sqrt_pos.2 hv
  have hM0 : (0 : ℝ) < M.card := by exact_mod_cast (by omega : 0 < M.card)
  have hp0 : (0 : ℝ) < (k : ℝ) / M.card := div_pos (by exact_mod_cast hk0) hM0
  have hp1 : (k : ℝ) / M.card < 1 := (div_lt_one hM0).2 (by exact_mod_cast hk)
  set P : ℝ := (k : ℝ) / M.card * (1 - k / M.card) with hP
  have hP0 : 0 < P := mul_pos hp0 (by linarith)
  have hP1 : P ≤ 1 / 4 := by rw [hP]; nlinarith [sq_nonneg ((k : ℝ) / M.card - 1 / 2)]
  have hsP := Real.sqrt_pos.2 hP0
  have hsP1 : √P ≤ 1 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  obtain ⟨x₀, hx₀⟩ := card_pos.1 (by omega : 0 < M.card)
  have hγ0 : 0 ≤ γ := (abs_nonneg _).trans (hγ x₀ hx₀)
  rcases le_or_gt 1 (10 * γ / √P) with h | h
  · linarith [sprob_le_one hk.le (fun X => √(vfac M k) * a ≤ ∑ x ∈ X, c x ∧
      ∑ x ∈ X, c x ≤ √(vfac M k) * b)]
  rw [div_lt_one hsP] at h
  obtain ⟨d1, d2, d3⟩ := slice_data hk0 hk hc hc2 hγ (by linarith)
  have hu1 : γ / √(vfac M k) ≤ γ / √P :=
    div_le_div_of_nonneg_left hγ0 hsP (Real.sqrt_le_sqrt (vfac_ge hk0 hk))
  have hu0 : 0 ≤ γ / √(vfac M k) := by positivity
  have h1 := (exPair hk0 hk hc (√(vfac M k))).small_ball d1 d2 (by positivity) d3 hab
  have e : ∑ T ∈ trip M k, tripW M k * (if a ≤ (∑ x ∈ T.1, c x) / √(vfac M k) ∧
      (∑ x ∈ T.1, c x) / √(vfac M k) ≤ b then 1 else 0) =
      sprob M k (fun X => √(vfac M k) * a ≤ ∑ x ∈ X, c x ∧ ∑ x ∈ X, c x ≤ √(vfac M k) * b) := by
    rw [← sprob_eq_trip hk0 hk]
    refine sum_congr rfl fun T _ => ?_
    simp only [div_le_iff₀' hs, le_div_iff₀' hs]
  rw [e] at h1
  refine h1.trans ?_
  have e2 : 10 * γ / √P = 10 * (γ / √P) := by ring
  rw [e2]; linarith

end LastTools
