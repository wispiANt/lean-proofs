module

public import Joined.Full.CoreIndex

@[expose] public section

/-! The error terms of `core_index`: real estimates with the constants fixed first. -/

open Finset Filter Window WindowRanks WindowShort
open scoped Topology BigOperators

namespace WindowFull

theorem small_missing {κ κ' δ₀ h : ℝ} (T₀ : ℝ) (hκ : 0 < κ) (hκ' : 0 < κ') (hδ₀ : 0 < δ₀)
    (hh : 0 < h) : ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ η → SmallMissing κ κ' δ₀ T₀ h δ := by
  have hp {p : ℝ} (hp : 0 < p) : Tendsto (fun δ : ℝ => δ^p) (𝓝 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
    rwa [Real.zero_rpow hp.ne'] at this
  have e₁ := (hp (show 0 < κ/2 by positivity)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))
  have e₂ := ((hp (show 0 < κ/4 by positivity)).const_mul (Real.exp (T₀^2/2))).eventually
    (gt_mem_nhds (show Real.exp (T₀^2/2) * 0 < 1/4 by norm_num))
  have e₃ := ((hp (show 0 < κ'/4 by positivity)).const_mul (Real.exp (T₀^2/2))).eventually
    (gt_mem_nhds (show Real.exp (T₀^2/2) * 0 < 1/4 by norm_num))
  have e₄ := ((hp (show 0 < 2/h by positivity)).comp (hp (show 0 < κ'/4 by positivity))).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))
  have e₅ := gt_mem_nhds (show (0 : ℝ) < min 1 δ₀ by positivity)
  obtain ⟨η, hη, H⟩ := Metric.eventually_nhds_iff.mp (e₁.and (e₂.and (e₃.and (e₄.and e₅))))
  refine ⟨η / 2, by positivity, fun δ h₀ h₁ => ?_⟩
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := H (y := δ) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h₀]; linarith)
  exact ⟨a₅.le.trans (min_le_left _ _), a₅.le.trans (min_le_right _ _), a₁.le, a₂.le, a₃.le, a₄.le⟩

theorem tilt_root {A D B T : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hB : 0 ≤ B) (hT : 0 < T) :
    Real.sqrt (A * (D * B / T)^2 + A * (D * B / T)^2) = Real.sqrt (2 * A) * D * (B / T) := by
  rw [show A * (D * B / T)^2 + A * (D * B / T)^2 = (2 * A) * (D * (B / T))^2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

/-- The sum of the tilted failures is a small multiple of `𝖡₂`. -/
theorem failure_eventual (C c T₀ A D C₀ : ℝ) (B₀ q : ℕ) (hC : 0 < C) (hc : 0 < c) (hA : 0 ≤ A)
    (hD : 0 ≤ D) (hC₀ : 0 < C₀) (hq : 1 ≤ q) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (L : ℕ) (δ B T : ℝ), 0 ≤ δ → δ ≤ η → 0 < T → 1 ≤ B →
      (L : ℝ) * δ ≤ C₀ * B → (L : ℝ) * Real.sqrt δ ≤ η * T →
      2 * ((4 * q * L : ℕ) : ℝ) *
          failureBudget C c T₀ B₀ q (Real.sqrt (A * (D * B / T)^2 + A * (D * B / T)^2)) δ ≤
        (640 * C₀ / q + ε) * B := by
  let X := (C*B₀+18*(B₀ : ℝ)^2)*B₀+2
  let Y := B₀ * (Real.sqrt ((B₀ : ℝ)*(16+C*B₀+18*(B₀ : ℝ)^2)) * Real.exp (B₀*T₀^2/2)) + 2
  let c' := min c 1
  have hc' : 0 < c' := by positivity
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : Tendsto (fun δ : ℝ => (8 * q * X * C₀) * δ^c') (𝓝 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 c' (Or.inr hc'.le)).tendsto
    rw [Real.zero_rpow hc'.ne'] at this
    simpa using this.const_mul (8 * q * X * C₀)
  obtain ⟨η₁, hη₁, H⟩ := Metric.eventually_nhds_iff.mp
    (hp.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)))
  let W := 8 * q * Y * (Real.sqrt (2 * A) * D) + 1
  have hW : 0 < W := by positivity
  refine ⟨min (η₁ / 2) (ε / 2 / W), by positivity, fun L δ B T h₀ h₁ hT hB hL hL' => ?_⟩
  have hB₀ : 0 ≤ B := by linarith
  have hsmall := H (y := δ) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h₀]
    linarith [h₁.trans (min_le_left _ _)])
  have hδc : 0 ≤ δ^c' := Real.rpow_nonneg h₀ _
  have hpow : δ^(1+c') = δ * δ^c' := by
    rw [Real.rpow_add' h₀ (by positivity), Real.rpow_one]
  rw [tilt_root hA hD hB₀ hT]
  unfold failureBudget
  change 2 * ((4 * q * L : ℕ) : ℝ) * (80 * (δ/(q : ℝ)^(8-1)) + X * δ^(1+c') +
    Real.sqrt (2 * A) * D * (B / T) * Real.sqrt δ * Y) ≤ _
  rw [hpow]
  have hq₀ : (0 : ℝ) < q := by linarith
  have t₁ : 640 * ((L : ℝ) * δ) / (q : ℝ)^6 ≤ 640 * C₀ / q * B := by
    have hp6 : (q : ℝ) ≤ (q : ℝ)^6 := by
      simpa using pow_le_pow_right₀ hq₁ (show 1 ≤ 6 by norm_num)
    calc
      _ ≤ 640 * (C₀ * B) / (q : ℝ)^6 := by gcongr
      _ ≤ 640 * (C₀ * B) / q := by gcongr
      _ = _ := by ring
  have t₂ : 8 * q * X * ((L : ℝ) * δ) * δ^c' ≤ ε / 2 * B := by
    calc
      _ ≤ 8 * q * X * (C₀ * B) * δ^c' := by gcongr
      _ = (8 * q * X * C₀ * δ^c') * B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall.le hB₀
  have t₃ : 8 * q * Y * (Real.sqrt (2 * A) * D) * (B / T) * ((L : ℝ) * Real.sqrt δ) ≤ ε / 2 * B := by
    have h₂ : (L : ℝ) * Real.sqrt δ ≤ ε / 2 / W * T :=
      hL'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hT.le)
    have hBT : 0 ≤ B / T := by positivity
    calc
      _ ≤ W * (B / T) * ((L : ℝ) * Real.sqrt δ) := by
        gcongr; dsimp only [W]; linarith
      _ ≤ W * (B / T) * (ε / 2 / W * T) := by gcongr
      _ = _ := by field_simp
  have e : 2 * ((4 * q * L : ℕ) : ℝ) * (80 * (δ/(q : ℝ)^(8-1)) + X * (δ * δ^c') +
      Real.sqrt (2 * A) * D * (B / T) * Real.sqrt δ * Y) =
      640 * ((L : ℝ) * δ) / (q : ℝ)^6 + 8 * q * X * ((L : ℝ) * δ) * δ^c' +
        8 * q * Y * (Real.sqrt (2 * A) * D) * (B / T) * ((L : ℝ) * Real.sqrt δ) := by
    push_cast
    field_simp
    ring
  rw [e]
  linarith

theorem exp_sub_one_le {x X : ℝ} (hx : 0 ≤ x) (hX : x ≤ X) : Real.exp x - 1 ≤ x * Real.exp X := by
  have h₁ : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h₂ : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h₃ := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos x).le
  have h₄ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hX) hx
  linarith

/-- The error of the average over the rows is a small multiple of `𝖡₂`. -/
theorem rows_eventual (A D V : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D) (hV : 0 ≤ V) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {a : Parameters} (b : Split a) (tI tO N₁ N₂ : ℕ) (B T : ℝ), 0 < T →
      0 ≤ B → B / T ≤ 2 → N₁ ≤ tI → N₂ ≤ tO →
      (tI : ℝ) / (a.r * b.K) + (tO : ℝ) / (a.r * b.g) ≤ η →
      rowsError b tI tO N₁ N₂ (A * (D * B / T)^2) (η * T^2) (V * T^2) ≤ ε * B := by
  let G₀ := A * (D * 2)^2
  have hG₀ : 0 ≤ G₀ := by positivity
  let W₁ := 3 * A * D^2 * Real.exp (3 * G₀) + 1
  let W₂ := Real.sqrt (A * D^2 * Real.exp G₀ * V) + 1
  have hW₁ : 0 < W₁ := by positivity
  have hW₂ : 0 < W₂ := by positivity
  refine ⟨min ((ε/2)^2 / W₁) (ε / 2 / W₂), by positivity, ?_⟩
  intro a b tI tO N₁ N₂ B T hT hB hBT h₁ h₂ hf
  set η := min ((ε/2)^2 / W₁) (ε / 2 / W₂)
  have hη : 0 < η := by positivity
  have eG : A * (D * B / T)^2 = A * D^2 * (B / T)^2 := by ring
  have hBT₀ : 0 ≤ B / T := by positivity
  have hG : A * (D * B / T)^2 ≤ G₀ := by
    rw [eG]
    calc
      _ ≤ A * D^2 * 2^2 := by gcongr
      _ = _ := by dsimp only [G₀]; ring
  have hG' : 0 ≤ A * (D * B / T)^2 := by positivity
  unfold rowsError
  have s₁ : Real.sqrt ((Real.exp (3 * (A * (D * B / T)^2)) - 1) * (η * T^2)) ≤ ε / 2 * B := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h := exp_sub_one_le (x := 3 * (A * (D * B / T)^2)) (X := 3 * G₀) (by positivity) (by linarith)
    calc
      _ ≤ 3 * (A * (D * B / T)^2) * Real.exp (3 * G₀) * (η * T^2) := by gcongr
      _ = (3 * A * D^2 * Real.exp (3 * G₀)) * η * B^2 := by field_simp
      _ ≤ W₁ * ((ε/2)^2 / W₁) * B^2 := by
        gcongr
        · dsimp only [W₁]; linarith
        · exact min_le_left _ _
      _ = _ := by field_simp
  have s₂ : Real.sqrt ((Real.exp (A * (D * B / T)^2) - 1) * (V * T^2)) ≤ W₂ * B := by
    have h := exp_sub_one_le (x := A * (D * B / T)^2) (X := G₀) hG' hG
    calc
      _ ≤ Real.sqrt ((A * D^2 * Real.exp G₀ * V) * B^2) := by
        refine Real.sqrt_le_sqrt ?_
        calc
          _ ≤ (A * (D * B / T)^2) * Real.exp G₀ * (V * T^2) := by gcongr
          _ = _ := by field_simp
      _ = Real.sqrt (A * D^2 * Real.exp G₀ * V) * B := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hB]
      _ ≤ _ := by gcongr; dsimp only [W₂]; linarith
  have hf' : ((tI : ℝ) - N₁) / (a.r * b.K) + ((tO : ℝ) - N₂) / (a.r * b.g) ≤ η := by
    refine le_trans (add_le_add ?_ ?_) hf
    · exact div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg N₁ : (0 : ℝ) ≤ N₁)])
        (by positivity)
    · exact div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg N₂ : (0 : ℝ) ≤ N₂)])
        (by positivity)
  have s₃ : (((tI : ℝ) - N₁) / (a.r * b.K) + ((tO : ℝ) - N₂) / (a.r * b.g)) *
      Real.sqrt ((Real.exp (A * (D * B / T)^2) - 1) * (V * T^2)) ≤ ε / 2 * B := by
    calc
      _ ≤ η * (W₂ * B) := mul_le_mul hf' s₂ (Real.sqrt_nonneg _) hη.le
      _ ≤ ε / 2 / W₂ * (W₂ * B) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  linarith

end WindowFull
