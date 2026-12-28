module

public import Joined.Window.WidthChange

@[expose] public section

/-! Scales used in §28.2. -/

open Finset Filter Window
open scoped Topology BigOperators

namespace WindowShort

variable {s : Sequence} {K : ℕ → ℕ} {c₁ : ℝ} {S : ℕ → ℝ}

set_option maxHeartbeats 1000000 in
/-- Scales used in §28.2: with `S H → 0` the slab counts at the ranks `0`, `-k` have
means within `τ S` of `|slab| / r`. -/
theorem slab_scales (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ᶠ i in atTop, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    {τ G B : ℝ} (hτ : 0 < τ) (hB : 0 < B) (hBG : B ≤ G) :
    ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      0 < (b.m : ℝ) ∧ 0 < (b.N : ℝ) ∧ G * (S i)^2 ≤ b.K ∧ G * (S i)^2 ≤ b.g ∧
      2 * (b.K : ℝ) ≤ b.m ∧ 4 * (b.g : ℝ) ≤ b.N ∧
      G * (s.params i).r * (S i)^2 ≤ b.m ∧ G * (s.params i).r * (S i)^2 ≤ b.N ∧
      ∀ u : ℝ, 0 ≤ u → u ≤ G * (s.params i).r * (S i)^2 → ∀ k : ℝ, |k| ≤ B * S i →
        |u * (b.K - k) / b.m - u / (s.params i).r| ≤ τ * S i ∧
        |u * (b.g + k) / b.N - u / (s.params i).r| ≤ τ * S i ∧
        u * (b.K - k) / b.m ≤ 3 * (u / (s.params i).r) ∧
        u * (b.g + k) / b.N ≤ 3 * (u / (s.params i).r) := by
  have hG : 0 < G := hB.trans_le hBG
  have hH := central_scale hs hP hA
  have hL := (log_odds_rate hs hP hA).eventually
    (lt_mem_nhds (show (1/2 : ℝ) < 1 by norm_num))
  let c := min 1 c₁
  have hc : 0 < c := lt_min one_pos hc₁
  have hc' : c ≤ 1 := min_le_left _ _
  let η := min 1 (min (c / (4 * (G + 1))) (τ * c / ((2 + 2 * B) * (G + 1))))
  have hη : 0 < η := by positivity
  filter_upwards [hH.2, hL, hS, hP, hA.2.1, pure_width_rates_pos hs hP,
    hSH.eventually (gt_mem_nhds hη), hA.2.2.1.eventually (gt_mem_nhds one_pos),
    hs.2.1.eventually_ge_atTop 8] with i h hL hS hPi hg hrt hη' hab hr8
  let b := Split.pure (s.params i) (K i)
  let r : ℝ := (s.params i).r
  have hr : (8 : ℝ) ≤ r := by
    change (8 : ℝ) ≤ ((s.params i).r : ℝ); exact_mod_cast hr8
  have hHp : 0 < b.H := h.1
  have hPp : 0 < b.P := h.2.2.1
  have hα : 0 < b.α := hrt.1
  have hβ : 0 < b.β := hrt.2
  change b.α + b.β < 1 at hab
  change S i * b.H < η at hη'
  change c₁ * (b.K : ℝ) ≤ b.g at hg
  have hS₀ : 0 < S i := by linarith
  have hP₂ : b.P^2 = b.K := Real.sq_sqrt (Nat.cast_nonneg _)
  have hK₀ : (0 : ℝ) < b.K := by rw [← hP₂]; positivity
  have hg' : c * (b.K : ℝ) ≤ b.g :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hK₀.le).trans hg
  have hg₀ : (0 : ℝ) < b.g := (mul_pos hc hK₀).trans_le hg'
  have hab₂ : b.α + b.β ≤ 2 * b.H := by
    have h₁ : 1/2 < b.ell / (b.α + b.β) := hL
    rw [lt_div_iff₀ (add_pos hα hβ)] at h₁
    have h₂ : b.ell ≤ b.H := le_add_of_nonneg_right (by positivity)
    linarith
  have hSK : (S i)^2 ≤ η * b.K := by
    have h₁ : 1 ≤ b.P * b.H := by
      have : 1 / b.P ≤ b.H := le_add_of_nonneg_left h.2.1
      rwa [div_le_iff₀ hPp, mul_comm] at this
    have h₂ : S i ≤ η * b.P := by
      calc
        S i ≤ S i * (b.P * b.H) := le_mul_of_one_le_right hS₀.le h₁
        _ = (S i * b.H) * b.P := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hη'.le hPp.le
    calc
      _ ≤ (η * b.P)^2 := pow_le_pow_left₀ hS₀.le h₂ 2
      _ = η * (η * b.K) := by rw [mul_pow, hP₂]; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (min_le_left _ _)
  have hm₀ : (0 : ℝ) < b.m := by
    exact_mod_cast Nat.add_pos_left (hs.1 i).1.2.1 ((s.params i).r * K i)
  have hN₀ : (0 : ℝ) < b.N := by exact_mod_cast Nat.sub_pos_of_lt hPi.2
  have hmα : r * b.K = (1 - b.α) * b.m := by
    unfold Split.α Split.a; field_simp; ring
  have hNβ : r * b.g = (1 + b.β) * b.N := by
    unfold Split.β Split.e; field_simp; ring
  have hmK : r * b.K ≤ b.m := by rw [hmα]; nlinarith
  have hNg : r * b.g ≤ 2 * b.N := by rw [hNβ]; nlinarith
  have hηG : G * η ≤ c / 4 := by
    have h₁ := (min_le_right 1 _).trans (min_le_left (c / (4 * (G + 1))) (τ * c / ((2 + 2 * B) * (G + 1))))
    calc
      _ ≤ G * (c / (4 * (G + 1))) := mul_le_mul_of_nonneg_left h₁ hG.le
      _ = c / 4 * (G / (G + 1)) := by field_simp
      _ ≤ c / 4 * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ = _ := mul_one _
  have hGK : G * (S i)^2 ≤ c / 4 * b.K := by
    calc
      _ ≤ G * (η * b.K) := mul_le_mul_of_nonneg_left hSK hG.le
      _ = G * η * b.K := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hηG hK₀.le
  have hGK' : G * (S i)^2 ≤ b.K / 4 := by nlinarith
  have hGg : G * (S i)^2 ≤ b.g / 4 := by linarith
  refine ⟨hm₀, hN₀, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · change 2 * (b.K : ℝ) ≤ b.m; nlinarith
  · change 4 * (b.g : ℝ) ≤ b.N; nlinarith
  · change G * r * (S i)^2 ≤ b.m
    have := mul_le_mul_of_nonneg_left hGK' (show 0 ≤ r by linarith)
    linarith [mul_pos (show 0 < r by linarith) hK₀]
  · change G * r * (S i)^2 ≤ b.N
    have := mul_le_mul_of_nonneg_left hGg (show 0 ≤ r by linarith)
    linarith [mul_pos (show 0 < r by linarith) hg₀]
  · intro u hu hu' k hk'
    change |u * (b.K - k) / b.m - u / r| ≤ τ * S i ∧ |u * (b.g + k) / b.N - u / r| ≤ τ * S i ∧
      u * (b.K - k) / b.m ≤ 3 * (u / r) ∧ u * (b.g + k) / b.N ≤ 3 * (u / r)
    change u ≤ G * r * (S i)^2 at hu'
    have hk := abs_nonneg k
    have hr₀ : 0 < r := by linarith
    have hur : u / r ≤ G * (S i)^2 := by rw [div_le_iff₀ hr₀]; linarith
    have hur₀ : 0 ≤ u / r := by positivity
    have hPH : 1 ≤ b.P * b.H := by
      have : 1 / b.P ≤ b.H := le_add_of_nonneg_left h.2.1
      rwa [div_le_iff₀ hPp, mul_comm] at this
    have hη1 : η ≤ 1 := min_le_left _ _
    have hSH₁ : S i ≤ b.H * b.K := by
      calc
        S i ≤ S i * (b.P * b.H) := le_mul_of_one_le_right hS₀.le hPH
        _ = (S i * b.H) * b.P := by ring
        _ ≤ 1 * b.P := mul_le_mul_of_nonneg_right (hη'.le.trans hη1) hPp.le
        _ ≤ (b.P * b.H) * b.P := mul_le_mul_of_nonneg_right hPH hPp.le
        _ = b.H * b.P^2 := by ring
        _ = _ := by rw [hP₂]
    have hrel : 2 * |k| / (c * b.K) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      have h₁ : S i ≤ (S i)^2 := by nlinarith
      have h₂ : B * S i ≤ G * (S i)^2 := mul_le_mul hBG h₁ hS₀.le hG.le
      linarith [mul_pos hc hK₀]
    have hbound : u / r * (b.α + b.β + 2 * |k| / (c * b.K)) ≤ τ * S i := by
      have e₁ : 2 * |k| / (c * b.K) ≤ 2 * B / c * b.H := by
        rw [div_le_iff₀ (by positivity)]
        calc
          _ ≤ 2 * (B * (b.H * b.K)) := by
            have := mul_le_mul_of_nonneg_left hSH₁ hB.le
            linarith
          _ = _ := by field_simp
      have e₃ : b.α + b.β + 2 * |k| / (c * b.K) ≤ (2 + 2 * B) / c * b.H := by
        have h₁ : 2 * b.H ≤ 2 / c * b.H := by
          refine mul_le_mul_of_nonneg_right ?_ hHp.le
          rw [le_div_iff₀ hc]; linarith
        have h₃ : 2 / c * b.H + 2 * B / c * b.H = (2 + 2 * B) / c * b.H := by ring
        linarith
      have h₄ : η ≤ τ * c / ((2 + 2 * B) * (G + 1)) := (min_le_right 1 _).trans (min_le_right _ _)
      calc
        _ ≤ G * (S i)^2 * ((2 + 2 * B) / c * b.H) :=
          mul_le_mul hur e₃ (by positivity) (by positivity)
        _ = (2 + 2 * B) * G / c * S i * (S i * b.H) := by ring
        _ ≤ (2 + 2 * B) * G / c * S i * (τ * c / ((2 + 2 * B) * (G + 1))) :=
          mul_le_mul_of_nonneg_left (hη'.le.trans h₄) (by positivity)
        _ = τ * S i * (G / (G + 1)) := by field_simp
        _ ≤ τ * S i * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
        _ = _ := mul_one _
    have hin : u * (b.K - k) / b.m - u / r = -(u / r * (b.α + r * k / b.m)) := by
      have : (b.K : ℝ) = (1 - b.α) * b.m / r := by rw [← hmα]; field_simp
      rw [this]; field_simp; ring
    have hout : u * (b.g + k) / b.N - u / r = u / r * (b.β + r * k / b.N) := by
      have : (b.g : ℝ) = (1 + b.β) * b.N / r := by rw [← hNβ]; field_simp
      rw [this]; field_simp; ring
    have f₁ : |r * k / b.m| ≤ 2 * |k| / (c * b.K) := by
      rw [abs_div, abs_mul, abs_of_pos hr₀, abs_of_pos hm₀,
        div_le_div_iff₀ hm₀ (by positivity)]
      have h₁ : c * b.K * r ≤ b.m := by nlinarith [mul_pos hr₀ hK₀]
      have h₂ := mul_le_mul_of_nonneg_left h₁ hk
      nlinarith [mul_nonneg hk hm₀.le]
    have f₂ : |r * k / b.N| ≤ 2 * |k| / (c * b.K) := by
      rw [abs_div, abs_mul, abs_of_pos hr₀, abs_of_pos hN₀,
        div_le_div_iff₀ hN₀ (by positivity)]
      have h₁ : r * (c * b.K) ≤ 2 * b.N := (mul_le_mul_of_nonneg_left hg' hr₀.le).trans hNg
      have h₂ := mul_le_mul_of_nonneg_left h₁ hk
      linarith
    have k₁ : |b.α + r * k / b.m| ≤ b.α + b.β + 2 * |k| / (c * b.K) := by
      have := abs_add_le b.α (r * k / b.m)
      rw [abs_of_pos hα] at this
      linarith
    have k₂ : |b.β + r * k / b.N| ≤ b.α + b.β + 2 * |k| / (c * b.K) := by
      have := abs_add_le b.β (r * k / b.N)
      rw [abs_of_pos hβ] at this
      linarith
    have b₁ : |u * (b.K - k) / b.m - u / r| ≤ u / r * (b.α + b.β + 2 * |k| / (c * b.K)) := by
      rw [hin, abs_neg, abs_mul, abs_of_nonneg hur₀]
      exact mul_le_mul_of_nonneg_left k₁ hur₀
    have b₂ : |u * (b.g + k) / b.N - u / r| ≤ u / r * (b.α + b.β + 2 * |k| / (c * b.K)) := by
      rw [hout, abs_mul, abs_of_nonneg hur₀]
      exact mul_le_mul_of_nonneg_left k₂ hur₀
    have h2 : u / r * (b.α + b.β + 2 * |k| / (c * b.K)) ≤ u / r * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) hur₀
    exact ⟨b₁.trans hbound, b₂.trans hbound, by linarith [(abs_le.mp (b₁.trans h2)).2],
      by linarith [(abs_le.mp (b₂.trans h2)).2]⟩

end WindowShort
