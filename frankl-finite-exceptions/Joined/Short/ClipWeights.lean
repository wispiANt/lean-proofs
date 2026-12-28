module

public import Joined.Short.SecondRates
public import Joined.Short.WeightExpansion

@[expose] public section

/-! §27.1(c): the expansion of the rank weights on a clip `M = o(1 / H)` under (A). -/

open Finset Filter Window WindowRanks
open scoped Topology

namespace WindowShort

variable {s : Sequence} {K : ℕ → ℕ} {c₁ : ℝ} {M : ℕ → ℕ}

/-- The clip consists of feasible ranks. -/
theorem clip_feasible (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hM : ∀ i, 1 ≤ M i)
    (hMH : Tendsto (fun i => (M i : ℝ) * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0)) :
    ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      b.m ≤ (s.params i).n ∧ b.K ≤ (s.params i).d ∧ (M i : ℝ)^2 ≤ b.K ∧
        ∀ j : ℤ, |(j : ℝ)| ≤ M i → Feasible b j := by
  filter_upwards [hP, slab_scales hs hc₁ hP hA (S := fun i => (M i : ℝ))
    (Eventually.of_forall fun i => by exact_mod_cast hM i) hMH (τ := 1) (B := 1) (G := 1)
    one_pos one_pos le_rfl] with i hPi hsc
  let b := Split.pure (s.params i) (K i)
  obtain ⟨_, _, hK, hg, hKm, hgN, _⟩ := hsc
  change 1 * (M i : ℝ)^2 ≤ b.K at hK
  change 1 * (M i : ℝ)^2 ≤ b.g at hg
  change 2 * (b.K : ℝ) ≤ b.m at hKm
  change 4 * (b.g : ℝ) ≤ b.N at hgN
  have h₁ : (1 : ℝ) ≤ M i := by exact_mod_cast hM i
  have h₂ : (M i : ℝ) ≤ (M i : ℝ)^2 := by nlinarith
  refine ⟨hPi.2.le, hPi.1, by linarith, fun j hj => ?_⟩
  obtain ⟨j₁, j₂⟩ := abs_le.mp hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (0 : ℝ) ≤ (b.K : ℝ) + j by linarith)
  · exact_mod_cast (show (b.K : ℝ) + j ≤ b.m by linarith)
  · exact_mod_cast (show (0 : ℝ) ≤ (b.g : ℝ) - j by linarith)
  · exact_mod_cast (show (b.g : ℝ) - j ≤ b.N by linarith)

theorem cStar_bounds (hs : s.Base) (hc₁ : 0 < c₁) (hA : AssumptionA s K c₁) :
    ∀ᶠ i in atTop, let b := Split.pure (s.params i) (K i)
      0 ≤ b.cStar ∧ b.cStar ≤ 2 * (1 + 1 / c₁) := by
  filter_upwards [hA.2.1, hA.1.eventually_ge_atTop 1, hs.2.1.eventually_ge_atTop 3] with i hg hK hr
  let b := Split.pure (s.params i) (K i)
  change 0 ≤ (1 + (b.K : ℝ) / b.g) / (1 - 1 / ((s.params i).r : ℝ)) ∧
    (1 + (b.K : ℝ) / b.g) / (1 - 1 / ((s.params i).r : ℝ)) ≤ _
  change c₁ * (b.K : ℝ) ≤ b.g at hg
  have hK₀ : (0 : ℝ) < b.K := by exact_mod_cast hK
  have hg₀ : (0 : ℝ) < b.g := lt_of_lt_of_le (by positivity) hg
  have hr₀ : (3 : ℝ) ≤ (s.params i).r := by exact_mod_cast hr
  have h₁ : 1 / ((s.params i).r : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h₂ : (b.K : ℝ) / b.g ≤ 1 / c₁ := by
    rw [div_le_div_iff₀ hg₀ hc₁]; linarith
  have h₃ : 0 ≤ (b.K : ℝ) / b.g := by positivity
  refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  have : 0 ≤ 1 / c₁ := by positivity
  nlinarith

set_option maxHeartbeats 400000 in
/-- `W_j / W_0 = φ(j/P) + ell j` on the clip, up to the errors of 27.1(c). -/
theorem clip_weight_expansion (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hM : ∀ i, 1 ≤ M i)
    (hMH : Tendsto (fun i => (M i : ℝ) * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ j : ℤ,
      let b := Split.pure (s.params i) (K i)
      |(j : ℝ)| ≤ M i → 0 < b.W 0 ∧
        |b.W j / b.W 0 - Real.exp (-(b.cStar * (j : ℝ)^2 / (2 * b.P^2))) - b.ell * j| ≤
          C * weightError b |(j : ℝ)| := by
  obtain ⟨c₀, C₁, hc₀, hC₁, hExp⟩ := rank_ratios.2.2 c₁ hc₁
  have hExp := (hExp s K hs hP hA).1
  have hEll := (log_odds_rate hs hP hA).eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  let B := 2 + 3 * C₁
  let c' := 2 * (1 + 1 / c₁)
  let F := Real.exp B
  let Y := C₁ + F * (8 + 6 * C₁^2) + c'
  have hc' : 0 < c' := by positivity
  have hF : 0 < F := Real.exp_pos _
  refine ⟨Y, by positivity, ?_⟩
  filter_upwards [hExp, hEll, clip_feasible hs hc₁ hP hA hM hMH, cStar_bounds hs hc₁ hA,
    (central_scale hs hP hA).2, basic_rates hs hc₁ hP hA (S := fun i => (M i : ℝ))
      (fun i => by exact_mod_cast hM i) hMH (θ := min 1 c₀) (by positivity)]
    with i hExp hEll hFeas hStar hSc hR j
  let b := Split.pure (s.params i) (K i)
  change |(j : ℝ)| ≤ M i → 0 < b.W 0 ∧
    |b.W j / b.W 0 - Real.exp (-(b.cStar * (j : ℝ)^2 / (2 * b.P^2))) - b.ell * j| ≤
      Y * weightError b |(j : ℝ)|
  intro hj
  obtain ⟨hm, hKd, hMK, hFeas⟩ := hFeas
  change b.m ≤ (s.params i).n at hm
  change b.K ≤ (s.params i).d at hKd
  change (M i : ℝ)^2 ≤ b.K at hMK
  have hα : 0 < b.α := hR.alpha
  have hβ : 0 < b.β := hR.beta
  have hsl : (b.α + b.β) * M i ≤ 1 := hR.slope.trans (min_le_left _ _)
  have hsq : (M i : ℝ)^2 ≤ min 1 c₀ * b.K := hR.square_K
  have hl₀ : 0 ≤ b.ell := hSc.2.1
  have hW0 : 0 < b.W 0 := hSc.2.2.2.1
  have hP₀ : 0 < b.P := hSc.2.2.1
  have hP₂ : b.P ^ 2 = b.K := Real.sq_sqrt (Nat.cast_nonneg _)
  have hK₀ : (0 : ℝ) < b.K := by rw [← hP₂]; positivity
  have hM₁ : (1 : ℝ) ≤ M i := by exact_mod_cast hM i
  have hMM : (M i : ℝ) ≤ (M i : ℝ)^2 := by nlinarith
  refine ⟨hW0, ?_⟩
  let r := b.α + b.β
  have hr : 0 < r := add_pos hα hβ
  have hlr : b.ell ≤ 2 * r := ((div_lt_iff₀ hr).mp hEll).le
  let x := |(j : ℝ)|
  have hx : 0 ≤ x := abs_nonneg _
  have hxM : x ≤ M i := hj
  have hxsq : (j : ℝ)^2 = x^2 := (sq_abs _).symm
  have hjK : |(j : ℝ)| ≤ c₀ * (K i : ℝ) := by
    refine (hj.trans hMM).trans (hsq.trans ?_)
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hK₀.le
  have h0 := hExp j hjK
  let e₁ := x / b.K
  let e₂ := x^3 / (b.K : ℝ)^2
  let e₃ := r * x^2 / b.K
  change |Real.log (b.W j / b.W 0) - b.ell * j + b.cStar * (j : ℝ)^2 / (2 * b.K)| ≤
    C₁ * (x / b.K + x^3 / (b.K : ℝ)^2 + r * (j : ℝ)^2 / b.K) at h0
  rw [hxsq] at h0
  change _ ≤ C₁ * (e₁ + e₂ + e₃) at h0
  have p₁ : 0 ≤ e₁ := by positivity
  have p₂ : 0 ≤ e₂ := by positivity
  have p₃ : 0 ≤ e₃ := by positivity
  have hxx : x^2 ≤ b.K := (pow_le_pow_left₀ hx hxM 2).trans hMK
  have q₁ : e₁ ≤ 1 := (div_le_one hK₀).mpr ((hxM.trans hMM).trans hMK)
  have q₂ : e₂ ≤ 1 := by
    have : e₂ = x^2 / b.K * e₁ := by dsimp only [e₂, e₁]; field_simp
    rw [this]
    exact mul_le_one₀ ((div_le_one hK₀).mpr hxx) p₁ q₁
  have hrx : r * x ≤ 1 := (mul_le_mul_of_nonneg_left hxM hr.le).trans hsl
  have q₃ : e₃ ≤ 1 := by
    have : e₃ = r * x * e₁ := by dsimp only [e₃, e₁]; ring
    rw [this]
    exact mul_le_one₀ hrx p₁ q₁
  let u := b.cStar * x^2 / (2 * b.K)
  let y := b.ell * (j : ℝ)
  let ρ := Real.log (b.W j / b.W 0) - y + u
  have hcs : 0 ≤ b.cStar := hStar.1
  have hcs' : b.cStar ≤ c' := hStar.2
  have hu : 0 ≤ u := by positivity
  have hρ : |ρ| ≤ C₁ * (e₁ + e₂ + e₃) := h0
  have hρ' : |ρ| ≤ 3 * C₁ := by
    have := mul_le_mul_of_nonneg_left (show e₁ + e₂ + e₃ ≤ 3 by linarith) hC₁.le
    linarith
  have hy : |y| ≤ 2 * (r * x) := by
    dsimp only [y]
    rw [abs_mul, abs_of_nonneg hl₀]
    have := mul_le_mul_of_nonneg_right hlr hx
    linarith
  have hB : |y + ρ| ≤ B := (abs_add_le _ _).trans (by dsimp only [B]; linarith)
  obtain ⟨f₁, f₂, f₃, f₄⟩ := hFeas j hj
  have hWj : 0 < b.W j := rank_weight_pos (rank_nonempty_of_bounds hm hKd f₁ f₂ f₃ f₄)
  have hWe : b.W j / b.W 0 = Real.exp (-u + y + ρ) := by
    rw [← Real.exp_log (div_pos hWj hW0)]
    congr 1
    dsimp only [ρ]; ring
  have hmain := exp_expansion hu hB
  rw [← hWe] at hmain
  have hexp : b.cStar * (j : ℝ)^2 / (2 * b.P^2) = u := by rw [hP₂, hxsq]
  rw [hexp]
  refine hmain.trans ?_
  let p := e₁ + e₂ + e₃
  let t₂ := r^2 * x^2
  let t₃ := r * x^3 / b.K
  have k₁ : (y + ρ)^2 ≤ 8 * t₂ + 6 * C₁^2 * p := by
    have := square_bound hy hρ hC₁.le hρ'
    rwa [mul_pow] at this
  have k₂ : |y| * u ≤ c' * t₃ := by
    refine (mul_le_mul_of_nonneg_right hy hu).trans ?_
    have e : 2 * (r * x) * u = b.cStar * t₃ := by dsimp only [u, t₃]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hcs' (by positivity)
  have hw : weightError b x = p + t₂ + t₃ := rfl
  have hp : 0 ≤ p := by positivity
  have ht₂ : 0 ≤ t₂ := by positivity
  have ht₃ : 0 ≤ t₃ := by positivity
  have k₃ := mul_le_mul_of_nonneg_left k₁ hF.le
  have m₁ : 0 ≤ C₁ * (t₂ + t₃) := by positivity
  have m₂ : 0 ≤ F * (8 * p + 6 * C₁^2 * t₂) := by positivity
  have m₃ : 0 ≤ F * ((8 + 6 * C₁^2) * t₃) := by positivity
  have m₄ : 0 ≤ c' * (p + t₂) := by positivity
  change |ρ| + F * (y + ρ)^2 + |y| * u ≤ Y * weightError b x
  change |ρ| ≤ C₁ * p at hρ
  rw [hw]
  dsimp only [Y]
  linarith

end WindowShort
