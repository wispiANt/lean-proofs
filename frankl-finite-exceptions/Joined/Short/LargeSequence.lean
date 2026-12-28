module

public import Joined.Short.LargeCoeff

@[expose] public section

/-! The large-coefficient estimate for the cutoff, along a sequence. -/

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowShort

variable {s : Sequence} {K : ℕ → ℕ} {c₁ : ℝ} {S : ℕ → ℝ} {M L : ℕ → ℕ} {μ : ℕ → ℝ}
  {c : (i : ℕ) → Fin (s.params i).n → ℝ}

/-- Fourth moment of the cutoff on the scale `S`. -/
def FourthMoment (s : Sequence) (K : ℕ → ℕ) (S : ℕ → ℝ) (M L : ℕ → ℕ) : Prop :=
  ∃ F : ℝ, 0 < F ∧ ∀ᶠ i in atTop,
    let b := Split.pure (s.params i) (K i)
    expectation (univ : Finset (ChainOrders b)) (fun o =>
      (familyCutoff b (s.family i) (M i) (L i) o : ℝ)^4) ≤ F * (S i)^4

/-- The sampling fractions are between `1 / (2r)` and `3 / r`. -/
theorem sampling_fractions (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ᶠ i in atTop, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0)) :
    ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      let r : ℝ := (s.params i).r
      0 < r ∧ 2 ≤ b.K ∧ 2 ≤ b.g ∧ 0 < b.m ∧ 0 < b.N ∧ b.K ≤ b.m ∧ b.g ≤ b.N ∧
      (b.K : ℝ) / b.m ≤ 3 / r ∧ (b.g : ℝ) / b.N ≤ 3 / r ∧
      1 / (4 * r) ≤ (b.K : ℝ) * (b.m - b.K) / (b.m * (b.m - 1)) ∧
      1 / (4 * r) ≤ (b.g : ℝ) * (b.N - b.g) / (b.N * (b.N - 1)) := by
  filter_upwards [hS, hs.2.1.eventually_ge_atTop 1,
    slab_scales hs hc₁ hP hA hS hSH (τ := 1) (B := 1) (G := 2) one_pos one_pos (by norm_num)]
    with i hS hr hsc
  let b := Split.pure (s.params i) (K i)
  let r : ℝ := (s.params i).r
  let T := S i
  obtain ⟨hm₀, hN₀, hGK, hGg, hKm, hgN, hGm, hGN, hav⟩ := hsc
  change 2 * T^2 ≤ (b.K : ℝ) at hGK
  change 2 * T^2 ≤ (b.g : ℝ) at hGg
  change 2 * (b.K : ℝ) ≤ b.m at hKm
  change 4 * (b.g : ℝ) ≤ b.N at hgN
  change (0 : ℝ) < b.m at hm₀
  change (0 : ℝ) < b.N at hN₀
  change 1 ≤ T at hS
  have hr₀ : 0 < r := by change (0 : ℝ) < ((s.params i).r : ℝ); exact_mod_cast hr
  have hTT : T ≤ T^2 := by nlinarith
  have hT₀ : 0 < T := by linarith
  have hK2 : (2 : ℝ) ≤ b.K := by nlinarith
  have hg2 : (2 : ℝ) ≤ b.g := by nlinarith
  obtain ⟨v₁, v₂, v₃, v₄⟩ := hav (2 * r * T^2) (by positivity) le_rfl 0
    (by simpa using hT₀.le)
  change |2 * r * T^2 * ((b.K : ℝ) - 0) / b.m - 2 * r * T^2 / r| ≤ 1 * T at v₁
  change |2 * r * T^2 * ((b.g : ℝ) + 0) / b.N - 2 * r * T^2 / r| ≤ 1 * T at v₂
  change 2 * r * T^2 * ((b.K : ℝ) - 0) / b.m ≤ 3 * (2 * r * T^2 / r) at v₃
  change 2 * r * T^2 * ((b.g : ℝ) + 0) / b.N ≤ 3 * (2 * r * T^2 / r) at v₄
  have hrr : 2 * r * T^2 / r = 2 * T^2 := by field_simp
  have hTsq : 0 < T^2 := by positivity
  have up {k D : ℝ} (h : 2 * r * T^2 * k / D ≤ 3 * (2 * r * T^2 / r)) : k / D ≤ 3 / r := by
    rw [hrr] at h
    rw [le_div_iff₀ hr₀]
    have h' : 2 * T^2 * (k / D * r) ≤ 2 * T^2 * 3 := by
      calc
        _ = 2 * r * T^2 * k / D := by ring
        _ ≤ _ := h.trans (le_of_eq (by ring))
    exact le_of_mul_le_mul_left h' (by positivity)
  have low {k D : ℝ} (hk : 2 ≤ k) (hD : 2 * k ≤ D)
      (h : |2 * r * T^2 * k / D - 2 * r * T^2 / r| ≤ 1 * T) :
      1 / (4 * r) ≤ k * (D - k) / (D * (D - 1)) := by
    rw [hrr] at h
    have hD₀ : 0 < D := by linarith
    have h₁ : 2 * T^2 * (1 / 2) ≤ 2 * T^2 * (r * (k / D)) := by
      have := (abs_le.mp h).1
      have e : 2 * T^2 * (r * (k / D)) = 2 * r * T^2 * k / D := by ring
      rw [e]; linarith
    have h₂ := le_of_mul_le_mul_left h₁ (by positivity)
    have h₃ : 1 / 2 ≤ (D - k) / (D - 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    calc
      1 / (4 * r) = 1 / 2 * (1 / 2) / r := by field_simp; norm_num
      _ ≤ (r * (k / D)) * ((D - k) / (D - 1)) / r := by gcongr
      _ = _ := by field_simp
  refine ⟨hr₀, by exact_mod_cast hK2, by exact_mod_cast hg2, by exact_mod_cast hm₀,
    by exact_mod_cast hN₀, ?_, ?_, ?_, ?_, low hK2 hKm (by simpa using v₁),
    low hg2 (by linarith) (by simpa using v₂)⟩
  · exact_mod_cast (show (b.K : ℝ) ≤ b.m by linarith)
  · exact_mod_cast (show (b.g : ℝ) ≤ b.N by linarith)
  · exact up (by simpa using v₃)
  · exact up (by simpa using v₄)

/-- **The large coefficients** (start of §28) from the fourth moment and the linear
approximation. -/
theorem large_of_linear (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ᶠ i in atTop, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (h : LinearCutoff s K S M L μ c) (hF : FourthMoment s K S M L) : LargeCoefficients s S c := by
  intro ε₀ hε₀
  obtain ⟨C, hC, hsq⟩ := h.square
  obtain ⟨F, hF₀, hF⟩ := hF
  let C' := 3 * C
  let D := 3 * (2 * C') + 2 * C'^2 + 1 + F
  have hD : 0 < D := by positivity
  let θ := ε₀ / (8 * D)
  have hθ : 0 < θ := by positivity
  let φ := θ * ε₀ / (8 * F)
  have hφ : 0 < φ := by positivity
  let E := C' / (4 * φ) + C'^2
  have hE : 0 < E := by positivity
  let A := 1 + 8 * E / (θ * ε₀)
  have hA₁ : 1 ≤ A := by dsimp only [A]; linarith [show 0 ≤ 8 * E / (θ * ε₀) by positivity]
  have hEA : E / A^2 ≤ θ * ε₀ / 8 := by
    rw [div_le_iff₀ (by positivity)]
    have h₁ : 8 * E / (θ * ε₀) ≤ A^2 := by
      have : 8 * E / (θ * ε₀) ≤ A := by dsimp only [A]; linarith
      nlinarith
    rw [div_le_iff₀ (by positivity)] at h₁
    linarith
  let ε := min 1 (θ * ε₀ / 32)
  have hε : 0 < ε := by positivity
  refine ⟨A, hA₁, ?_⟩
  filter_upwards [hS, hP, h.centred, hsq, hF, h.residual ε hε, h.mean ε hε,
    sampling_fractions hs hc₁ hP hA hS hSH] with i hS hPi hcen hsq hF hres hmean hfr
  let b := Split.pure (s.params i) (K i)
  obtain ⟨hr₀, hK₂, hg₂, hm₀, hN₀, hK, hg, hρ₁, hρ₂, hκ₁, hκ₂⟩ := hfr
  have hS₀ : 0 < S i := by linarith
  have hR : expectation (univ : Finset (ChainOrders b)) (fun o =>
      ((familyCutoff b (s.family i) (M i) (L i) o : ℝ) -
        score (c i) ((chainOfOrders o).row 0))^2) ≤ θ * ε₀ / 8 * (S i)^2 := by
    have k₁ : expectation (univ : Finset (ChainOrders b)) (fun o =>
        ((familyCutoff b (s.family i) (M i) (L i) o : ℝ) -
          score (c i) ((chainOfOrders o).row 0))^2) ≤
        2 * expectation (univ : Finset (ChainOrders b)) (fun o =>
          ((familyCutoff b (s.family i) (M i) (L i) o : ℝ) - μ i -
            score (c i) ((chainOfOrders o).row 0))^2) + 2 * (μ i)^2 := by
      have hc : expectation (univ : Finset (ChainOrders b)) (fun _ => 2 * (μ i)^2) =
          2 * (μ i)^2 := by
        have : ((univ : Finset (ChainOrders b)).card : ℝ) ≠ 0 := by
          exact_mod_cast univ_nonempty.card_pos.ne'
        unfold expectation; rw [sum_const, nsmul_eq_mul]; field_simp
      rw [← expectation_mul', ← hc, ← expectation_add']
      refine expectation_mono' fun o _ => ?_
      nlinarith [sq_nonneg ((familyCutoff b (s.family i) (M i) (L i) o : ℝ) - 2 * μ i -
        score (c i) ((chainOfOrders o).row 0))]
    have k₂ : (μ i)^2 ≤ ε * (S i)^2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hmean 2
      rw [sq_abs, mul_pow] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      have := min_le_left 1 (θ * ε₀ / 32)
      change ε ≤ 1 at this
      nlinarith
    have k₃ : ε ≤ θ * ε₀ / 32 := min_le_right _ _
    have := mul_le_mul_of_nonneg_right k₃ (sq_nonneg (S i))
    refine k₁.trans ?_
    change expectation _ _ ≤ _ at hres
    linarith
  have hsq' : 3 / ((s.params i).r : ℝ) * ∑ x, (c i x)^2 ≤ C' * (S i)^2 := by
    refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans (le_of_eq ?_)
    dsimp only [C']; field_simp
  have key := large_finite (b := b) hPi.2.le hm₀ hN₀ hK₂ hg₂ hK hg hcen (by positivity)
    hκ₁ hκ₂ hρ₁ hρ₂ (A := A) (θ := θ) (φ := φ) (by linarith) hS₀ hθ hφ hsq' hF hR
  have hbr : θ * (3 * (2 * C') + 2 * (C'^2 / A^2) + 1 + F) +
      (φ * F + C' / A^2 / (4 * φ) + C'^2 / A^2 + θ * ε₀ / 8) / (4 * θ) ≤ ε₀ / 4 := by
    have q₁ : C'^2 / A^2 ≤ C'^2 := div_le_self (sq_nonneg _) (by nlinarith)
    have q₂ : θ * (3 * (2 * C') + 2 * (C'^2 / A^2) + 1 + F) ≤ ε₀ / 8 := by
      calc
        _ ≤ θ * D := by dsimp only [D]; gcongr
        _ = _ := by dsimp only [θ]; field_simp
    have q₃ : φ * F = θ * ε₀ / 8 := by dsimp only [φ]; field_simp
    have q₄ : C' / A^2 / (4 * φ) + C'^2 / A^2 = E / A^2 := by dsimp only [E]; field_simp
    have q₅ : (φ * F + C' / A^2 / (4 * φ) + C'^2 / A^2 + θ * ε₀ / 8) / (4 * θ) ≤ ε₀ / 8 := by
      rw [div_le_iff₀ (by positivity), q₃]
      have : 0 < θ * ε₀ := by positivity
      linarith
    linarith
  have h₂ := key.trans (mul_le_mul_of_nonneg_left hbr (sq_nonneg (S i)))
  rw [one_div, inv_mul_le_iff₀ (by positivity)] at h₂
  refine h₂.trans (le_of_eq ?_)
  ring

end WindowShort
