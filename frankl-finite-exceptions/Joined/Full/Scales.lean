module

public import Joined.Full.CoreIndex
public import Joined.Full.Statement
public import Joined.Window.LogRate
public import Joined.Window.WidthTransfer

@[expose] public section

/-! The size conditions of the tree hold along the sequence. -/

open Finset Filter Window WindowMerge WindowTree WindowRanks WindowShort
open scoped Topology BigOperators

namespace WindowFull

variable {s : Sequence} {K : ℕ → ℕ} {S : ℕ → ℝ} {M L : ℕ → ℕ} {μ : ℕ → ℝ} {c₁ : ℝ}
  {c : (i : ℕ) → Fin (s.params i).n → ℝ}

theorem merger_scale (h : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ C U : ℝ, 0 ≤ C * U → C * U ≤ η →
      completedMergerPowerError C U h ≤ 1/100 ∧ completedMergerPowerError C U 2 ≤ 1/10 ∧
        completedMergerMeanError C h * U ≤ 1/100 := by
  let A (h : ℝ) : ℝ := (Nat.cast 24 : ℝ) * (((Nat.cast 2 : ℝ)*(Nat.cast 3 : ℝ)^(h-1))*
      ((Nat.cast 2 : ℝ)/(1-(h-1)*((Nat.cast 127 : ℝ)/(Nat.cast 129 : ℝ))))^
        ((Nat.cast 129 : ℝ)/(Nat.cast 256 : ℝ)))
  let B : ℝ := ((Nat.cast 4 : ℝ)*(1+1/(h/(Nat.cast 2 : ℝ)-1)))^2
  have hB : 0 ≤ B := sq_nonneg _
  let Z := 1 + |A h| + |A 2| + B
  have hZ : 0 < Z := by positivity
  refine ⟨1 / (100 * Z), by positivity, fun C U h₀ h₁ => ?_⟩
  have hZ₁ : Z * (C * U) ≤ 1/100 := by
    have := mul_le_mul_of_nonneg_left h₁ hZ.le
    refine this.trans (le_of_eq ?_)
    field_simp
  have key (x : ℝ) (hx : x ≤ Z) : x * (C * U) ≤ 1/100 :=
    (mul_le_mul_of_nonneg_right hx h₀).trans hZ₁
  have e (h : ℝ) : completedMergerPowerError C U h = A h * (C * U) := by
    unfold completedMergerPowerError; dsimp only [A]; ring
  have e' : completedMergerMeanError C h * U = B * (C * U) := by
    unfold completedMergerMeanError; dsimp only [B]; ring
  have a₁ := le_abs_self (A h)
  have a₂ := le_abs_self (A 2)
  have a₃ := abs_nonneg (A h)
  have a₄ := abs_nonneg (A 2)
  rw [e, e, e']
  exact ⟨key _ (by dsimp only [Z]; linarith), (key _ (by dsimp only [Z]; linarith)).trans (by norm_num),
    key _ (by dsimp only [Z]; linarith)⟩

theorem rooms_eventually (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ i, 1 ≤ S i) (h : ClipFields s K S M L μ c)
    (hML : Tendsto (fun i => (M i : ℝ) / L i) atTop atTop) (q k₀ : ℕ) (hq : 8000 < q) (h₀ : ℝ) :
    ∀ᶠ i in atTop, Rooms (s.params i) (K i) (M i) (L i) q k₀ h₀ := by
  obtain ⟨η, hη, hmerge⟩ := merger_scale h₀
  let ε := min (1/8) (min (c₁/8) (η / 9200000))
  have hε : 0 < ε := by positivity
  filter_upwards [hs.2.1.eventually_ge_atTop (q * q), hP, h.wide 1, h.clip,
    hML.eventually_ge_atTop (4 * q : ℝ), h.curvature.eventually (gt_mem_nhds hε),
    hA.1.eventually_ge_atTop (8000 + 2 * k₀), hA.2.1, pure_width_rates_pos hs hP,
    hA.1.eventually_ge_atTop ⌈k₀ / c₁⌉₊,
    hA.2.2.1.eventually (gt_mem_nhds (show (0 : ℝ) < 1/19 by norm_num))]
    with i hr hPi hw hLM hq' hcur hK hg hrt hK' hab
  let b := Split.pure (s.params i) (K i)
  obtain ⟨hv, hrt', hu, -⟩ := hs.1 i
  have hL₁ : 1 ≤ L i := by
    have : (1 : ℝ) < L i := by linarith [hS i]
    exact_mod_cast this.le
  have hL₀ : (1 : ℝ) ≤ L i := by exact_mod_cast hL₁
  have hM₁ : (1 : ℝ) ≤ M i := by exact_mod_cast h.pos i
  have hK₀ : (8000 : ℝ) ≤ K i := by exact_mod_cast (show 8000 ≤ K i by omega)
  have hKp : (0 : ℝ) < K i := by linarith
  have hMM : (M i : ℝ) ≤ (M i : ℝ)^2 := by nlinarith
  have hMK : (M i : ℝ) ≤ ε * K i := by
    have : (M i : ℝ)^2 ≤ ε * K i := by rw [← div_le_iff₀ hKp]; exact hcur.le
    linarith
  have hε₁ : ε ≤ 1/8 := min_le_left _ _
  have hε₂ : ε ≤ c₁/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₃ : ε ≤ η / 9200000 := (min_le_right _ _).trans (min_le_right _ _)
  change c₁ * (K i : ℝ) ≤ b.g at hg
  have g₁ : 8 * M i ≤ K i := by
    exact_mod_cast (show (8 : ℝ) * M i ≤ K i by nlinarith)
  have g₂ : 8 * M i ≤ b.g := by
    exact_mod_cast (show (8 : ℝ) * M i ≤ b.g by nlinarith)
  have hclip : 4 * q * L i ≤ M i := by
    rw [le_div_iff₀ (by linarith)] at hq'
    exact_mod_cast hq'
  have hk₀g : k₀ ≤ b.g := by
    have h₁ : (k₀ : ℝ) / c₁ ≤ K i := (Nat.le_ceil _).trans (by exact_mod_cast hK')
    rw [div_le_iff₀ hc₁] at h₁
    exact_mod_cast (show (k₀ : ℝ) ≤ b.g by linarith)
  have hNpos : (0 : ℝ) < b.N := by
    exact_mod_cast (show 0 < (s.params i).n - b.m from Nat.sub_pos_of_lt hPi.2)
  have hβ : b.β < 1/19 := by
    have : b.α + b.β < 1/19 := hab
    linarith [show 0 < b.α from hrt.1]
  have hout : 19 * ((s.params i).r * b.g) ≤ 20 * b.N := by
    have h₁ : ((s.params i).r : ℝ) * ((b.g : ℝ) / b.N) < 20/19 := by
      have : b.β = (s.params i).r * ((b.g : ℝ) / b.N) - 1 := rfl
      linarith
    rw [← mul_div_assoc, div_lt_iff₀ hNpos] at h₁
    exact_mod_cast (show (19 : ℝ) * ((s.params i).r * b.g) ≤ 20 * b.N by linarith)
  have hqq : 8000 * q ≤ q * q := Nat.mul_le_mul_right _ hq.le
  have hz : 8 * (s.params i).r / q + 1 ≤ (s.params i).t := by
    have h₁ : 8 * (s.params i).r / q ≤ (s.params i).r / 1000 := by
      calc
        _ ≤ 8 * (s.params i).r / 8000 := Nat.div_le_div_left hq.le (by norm_num)
        _ = _ := by omega
    omega
  refine ⟨hr, hPi.1, hPi.2.le, hu, hL₁, hclip, g₁, g₂, by omega, by omega,
    by change k₀ ≤ b.g + L i; omega, hout, hz, ?_⟩
  refine hmerge _ _ (by positivity) ?_
  have hU : 2 + ((4 * q * L i : ℕ) : ℝ) + L i ≤ 4 * M i := by
    have h₁ : ((4 * q * L i : ℕ) : ℝ) ≤ M i := by exact_mod_cast hclip
    have h₂ : (L i : ℝ) ≤ M i := by exact_mod_cast hLM
    linarith
  calc
    _ ≤ 2300000 / (K i : ℝ) * (4 * M i) := mul_le_mul_of_nonneg_left hU (by positivity)
    _ = 9200000 * (M i / K i : ℝ) := by ring
    _ ≤ 9200000 * ε := by gcongr; rwa [div_le_iff₀ hKp]
    _ ≤ η := by linarith

/-- The curvature terms of the tree vanish. -/
theorem curvature_eventually (hA : AssumptionA s K c₁) (h : ClipFields s K S M L μ c)
    (q : ℕ) (h₀ : ℝ) (hclip : ∀ᶠ i in atTop, 4 * q * L i ≤ M i) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, curvatureBudget (4 * q * L i) (L i) (K i) q h₀ ≤ ε := by
  let Q : ℝ := ((q : ℝ)+1)^2
  let X : ℝ := 230 * Q
  let Y : ℝ := 2300000*(4*(1+1/(h₀/2-1)))^2 * 4 *
    ((1+(1/260 : ℝ))*((q : ℝ)+1)*4 + 2*(2*(120*(1+(1/260 : ℝ)))))/(2*(1/260 : ℝ))
  let Z : ℝ := (q : ℝ)^(-83/200 : ℝ)/(1-(5/4 : ℝ)^(-83/200 : ℝ))
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hZ : 0 ≤ Z := by
    refine div_nonneg (by positivity) (sub_nonneg.mpr ?_)
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hW : 0 < (X + Y) * Z + 1 := by positivity
  filter_upwards [h.clip, hclip, hA.1.eventually_ge_atTop 1,
    h.curvature.eventually (gt_mem_nhds (show 0 < ε / ((X + Y) * Z + 1) by positivity))]
    with i hLM hc hK hcur
  have hKp : (0 : ℝ) < K i := by exact_mod_cast hK
  have hm : ((4 * q * L i : ℕ) : ℝ) ≤ M i := by exact_mod_cast hc
  have hl : (L i : ℝ) ≤ M i := by exact_mod_cast hLM
  have hm₀ : (0 : ℝ) ≤ ((4 * q * L i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hl₀ : (0 : ℝ) ≤ L i := Nat.cast_nonneg _
  set v := (M i : ℝ)^2 / K i
  have hv : 0 ≤ v := by positivity
  have s₁ : ((4 * q * L i : ℕ) : ℝ)^2 ≤ (M i : ℝ)^2 := pow_le_pow_left₀ hm₀ hm 2
  have s₂ : (((4 * q * L i : ℕ) : ℝ) + L i)^2 ≤ 4 * (M i : ℝ)^2 := by nlinarith
  have d₀ : (230*(((4 * q * L i : ℕ) : ℝ))^2/K i)*((q : ℝ)+1)^2 ≤ X * v := by
    calc
      _ ≤ (230*(M i : ℝ)^2/K i)*((q : ℝ)+1)^2 := by gcongr
      _ = _ := by dsimp only [X, Q, v]; ring
  have d₁ : 2300000*(4*(1+1/(h₀/2-1)))^2 * 4*((1+(1/260 : ℝ))*((q : ℝ)+1)*
      (((4 * q * L i : ℕ) : ℝ)+L i)^2+2*(2*(120*(1+(1/260 : ℝ))*((4 * q * L i : ℕ) : ℝ)^2)))/
        (2*(1/260 : ℝ)*K i) ≤ Y * v := by
    calc
      _ ≤ 2300000*(4*(1+1/(h₀/2-1)))^2 * 4*((1+(1/260 : ℝ))*((q : ℝ)+1)*
          (4 * (M i : ℝ)^2)+2*(2*(120*(1+(1/260 : ℝ))*(M i : ℝ)^2)))/(2*(1/260 : ℝ)*K i) := by
        gcongr
      _ = _ := by dsimp only [Y, v]; field_simp
  have d : max ((230*(((4 * q * L i : ℕ) : ℝ))^2/K i)*((q : ℝ)+1)^2)
      (2300000*(4*(1+1/(h₀/2-1)))^2 * 4*((1+(1/260 : ℝ))*((q : ℝ)+1)*
      (((4 * q * L i : ℕ) : ℝ)+L i)^2+2*(2*(120*(1+(1/260 : ℝ))*((4 * q * L i : ℕ) : ℝ)^2)))/
        (2*(1/260 : ℝ)*K i)) ≤ (X + Y) * v :=
    max_le (d₀.trans (by nlinarith)) (d₁.trans (by nlinarith))
  have hcur' : v * ((X + Y) * Z + 1) ≤ ε := by
    have := hcur.le
    rwa [le_div_iff₀ hW] at this
  unfold curvatureBudget
  calc
    _ = _ * Z := mul_div_assoc _ _ _
    _ ≤ ((X + Y) * v) * Z := mul_le_mul_of_nonneg_right d hZ
    _ ≤ ε := by nlinarith

end WindowFull
