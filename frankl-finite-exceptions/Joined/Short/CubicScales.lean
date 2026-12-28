module

public import Joined.Full.Fields
public import Joined.Full.Scales
public import Joined.Short.CoreIndexJ

@[expose] public section

open Finset Filter Window WindowMerge WindowTree WindowRanks WindowFull
open scoped Topology BigOperators

namespace WindowShort

variable {s : Sequence} {K L : ℕ → ℕ} {c₁ : ℝ}

theorem rooms_J (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hL : ∀ i, 1 ≤ L i) (J q k₀ : ℕ) (hJ : 8 ≤ J) (hq : 1000 * J < q)
    (hcurv : Tendsto (fun i => ((4 * q * L i : ℕ) : ℝ)^2 / K i) atTop (𝓝 0)) (h₀ : ℝ) :
    ∀ᶠ i in atTop, RoomsJ (s.params i) (K i) (4 * q * L i) (L i) J q k₀ h₀ := by
  let M i := 4 * q * L i
  have hLM' (i : ℕ) : L i ≤ M i := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨η, hη, hmerge⟩ := merger_scale h₀
  let ε := min (1/8) (min (c₁/8) (η / 9200000))
  have hε : 0 < ε := by positivity
  filter_upwards [hs.2.1.eventually_ge_atTop (q * q), hP, hcurv.eventually (gt_mem_nhds hε),
    hA.1.eventually_ge_atTop (8000 + 2 * k₀), hA.2.1, pure_width_rates_pos hs hP,
    hA.1.eventually_ge_atTop ⌈k₀ / c₁⌉₊,
    hA.2.2.1.eventually (gt_mem_nhds (show (0 : ℝ) < 1/19 by norm_num))]
    with i hr hPi hcur hK hg hrt hK' hab
  let b := Split.pure (s.params i) (K i)
  obtain ⟨hv, hrt', hu, -⟩ := hs.1 i
  change (M i : ℝ)^2 / K i < ε at hcur
  have hL₁ : 1 ≤ L i := hL i
  have hLM := hLM' i
  have hL₀ : (1 : ℝ) ≤ L i := by exact_mod_cast hL₁
  have hM₁ : (1 : ℝ) ≤ M i := by exact_mod_cast (hL₁.trans hLM)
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
  have hclip : 4 * q * L i ≤ M i := le_rfl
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
  have hqq : 8000 * q ≤ q * q := Nat.mul_le_mul_right _ (by omega)
  have hz : J * (s.params i).r / q + 1 ≤ (s.params i).t := by
    have h₁ : J * (s.params i).r / q ≤ (s.params i).r / 1000 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      have h₂ : J * (s.params i).r / q * q ≤ J * (s.params i).r := Nat.div_mul_le_self _ _
      have h₃ : J * (s.params i).r / q * (1000 * J) ≤ J * (s.params i).r / q * q :=
        Nat.mul_le_mul_left _ hq.le
      have h₄ : J * (J * (s.params i).r / q * 1000) ≤ J * (s.params i).r := by
        calc _ = J * (s.params i).r / q * (1000 * J) := by ring
          _ ≤ _ := h₃.trans h₂
      exact Nat.le_of_mul_le_mul_left h₄ (by omega)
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
theorem curvature_budget_small (hA : AssumptionA s K c₁) (q : ℕ) (hq : 1 ≤ q)
    (hcurv : Tendsto (fun i => ((4 * q * L i : ℕ) : ℝ)^2 / K i) atTop (𝓝 0)) (h₀ : ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, curvatureBudget (4 * q * L i) (L i) (K i) q h₀ ≤ ε := by
  let M i := 4 * q * L i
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
  filter_upwards [hA.1.eventually_ge_atTop 1,
    hcurv.eventually (gt_mem_nhds (show 0 < ε / ((X + Y) * Z + 1) by positivity))]
    with i hK hcur
  change (M i : ℝ)^2 / K i < _ at hcur
  have hLM : L i ≤ M i := Nat.le_mul_of_pos_left _ (by omega)
  have hc : 4 * q * L i ≤ M i := le_rfl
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

/-- 24.3 on the clip, without a condition on the gain. -/
theorem residual_bound {M : ℕ → ℕ} {μ : ℕ → ℝ} {c : (i : ℕ) → Fin (s.params i).n → ℝ}
    (hc₁ : 0 < c₁) (hV : (cutoffSequence s K M L μ c).Valid c₁)
    (hp : (cutoffSequence s K M L μ c).Projected) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      CenteredOnParts b (c i) ∧
      (𝔼 o : ChainOrders b, cutoffResidual b (s.family i) (M i) (L i) (μ i) (c i) o) = 0 ∧
      (𝔼 o : ChainOrders b, (cutoffResidual b (s.family i) (M i) (L i) (μ i) (c i) o)^2) ≤
        C * (M i : ℝ) * ((cutoffSequence s K M L μ c).gain i + (M i : ℝ)^2 / K i) := by
  obtain ⟨C, hC, h3⟩ := split_projection c₁ hc₁
  refine ⟨C, hC, ?_⟩
  filter_upwards [h3 _ hV hp, hV.2.2.2.2, hp] with i h₁ hv hp
  have h₁' : pairAggregateError ((cutoffSequence s K M L μ c).tests i) +
      ((cutoffSequence s K M L μ c).tests i).average
        (fun o u => ((cutoffSequence s K M L μ c).residual i o u)^2) ≤
      C * (M i : ℝ) * ((cutoffSequence s K M L μ c).gain i + (M i : ℝ)^2 / K i) := h₁
  rw [cutoffSequence_residual] at h₁'
  have h₀ : 0 ≤ pairAggregateError ((cutoffSequence s K M L μ c).tests i) :=
    pairAggregateError_nonneg _ hv
  have hm := familyTests_average_cutoff (b := Split.pure (s.params i) (K i)) (D := s.family i)
    (M := M i) (L := L i) fun o t => (t : ℝ) - μ i - score (c i) ((chainOfOrders o).row 0)
  refine ⟨hp.1, ?_, ?_⟩
  · rw [← expectation_univ]
    exact hm.symm.trans hp.2.1
  · rw [← expectation_univ]
    dsimp only at h₁'
    have : expectation (univ : Finset (ChainOrders (Split.pure (s.params i) (K i)))) (fun o =>
        ((familyCutoff (Split.pure (s.params i) (K i)) (s.family i) (M i) (L i) o : ℝ) - μ i -
          score (c i) ((chainOfOrders o).row 0))^2) ≤
        C * (M i : ℝ) * ((cutoffSequence s K M L μ c).gain i + (M i : ℝ)^2 / K i) := by linarith
    exact this

/-- The unmarked slots of the two parts: their densities are `o(1/P)`. -/
theorem free_slots (hs : s.Base) (hP : PureWidths s K) (hA : AssumptionA s K c₁)
    (hρ : LittleO (fun i => let b := Split.pure (s.params i) (K i); b.α + b.β)
      fun i => 1 / (Split.pure (s.params i) (K i)).P) :
    ∀ᶠ i in atTop,
      let a := s.params i
      let b := Split.pure a (K i)
      ((a.t : ℝ) / (a.r * b.K) + ((a.t + a.u.toNat : ℕ) : ℝ) / (a.r * b.g)) * b.P ≤ 1 := by
  filter_upwards [hs.2.1.eventually_ge_atTop 1, hP, hA.1.eventually_ge_atTop 1, hA.2.1,
    hA.2.2.1.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)), pure_width_rates_pos hs hP,
    (central_scale hs hP hA).2, hρ (1/2) (by norm_num)] with i hr hPi hK hg hab hrt hsc hsm
  let a := s.params i
  let b := Split.pure a (K i)
  have hr₀ : (0 : ℝ) < a.r := by exact_mod_cast hr
  have hK₀ : (0 : ℝ) < b.K := by exact_mod_cast hK
  have hP₀ : 0 < b.P := hsc.2.2.1
  have hα : 0 < b.α := hrt.1
  have hβ : 0 < b.β := hrt.2
  change b.α + b.β < 1/2 at hab
  have hm₀ : (0 : ℝ) < b.m := by
    have h : 0 < b.m := Nat.add_pos_left (hs.1 i).1.2.1 _
    exact_mod_cast h
  have hN₀ : (0 : ℝ) < b.N := by exact_mod_cast (show 0 < a.n - b.m from Nat.sub_pos_of_lt hPi.2)
  have em : (b.m : ℝ) = a.t + a.r * b.K := by
    change ((a.t + a.r * K i : ℕ) : ℝ) = _; push_cast; rfl
  have eα : (a.t : ℝ) = b.α * b.m := by
    have : b.α = 1 - a.r * ((b.K : ℝ) / b.m) := rfl
    rw [this]; field_simp; linarith
  have eN : (b.N : ℝ) + ((a.t + a.u.toNat : ℕ) : ℝ) = a.r * b.g := by
    have h₁ : ((a.u.toNat : ℕ) : ℤ) = (a.r : ℤ) * a.d - a.n := Int.toNat_of_nonneg (hs.1 i).2.2.1
    have h₂ : b.K + b.g = a.d := Nat.add_sub_cancel' hPi.1
    have h₃ : (b.m : ℤ) = a.t + a.r * K i := by
      change ((a.t + a.r * K i : ℕ) : ℤ) = _; push_cast; ring
    have h₄ : (b.m : ℤ) + b.N = a.n := by exact_mod_cast Nat.add_sub_cancel' hPi.2.le
    have h₅ : (a.r : ℤ) * a.d = a.r * K i + a.r * b.g := by
      rw [← h₂]; push_cast; change (a.r : ℤ) * ((K i : ℤ) + b.g) = _; ring
    have : ((b.N + (a.t + a.u.toNat) : ℕ) : ℤ) = ((a.r * b.g : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have eβ : ((a.t + a.u.toNat : ℕ) : ℝ) = b.β * b.N := by
    have : b.β = a.r * ((b.g : ℝ) / b.N) - 1 := rfl
    rw [this]; field_simp; linarith
  have hrg : 0 < (a.r : ℝ) * b.g := by rw [← eN, eβ]; positivity
  have h₁ : (a.t : ℝ) / (a.r * b.K) ≤ 2 * b.α := by
    rw [div_le_iff₀ (by positivity)]
    have h₂ : (b.m : ℝ) ≤ 2 * (a.r * b.K) := by
      have : b.α * b.m ≤ 1/2 * b.m := mul_le_mul_of_nonneg_right (by linarith) hm₀.le
      linarith
    calc (a.t : ℝ) = b.α * b.m := eα
      _ ≤ b.α * (2 * (a.r * b.K)) := mul_le_mul_of_nonneg_left h₂ hα.le
      _ = _ := by ring
  have h₂ : ((a.t + a.u.toNat : ℕ) : ℝ) / (a.r * b.g) ≤ 2 * b.β := by
    rw [div_le_iff₀ hrg, ← eN, eβ]
    have : 0 ≤ b.β * b.N := by positivity
    have : 0 ≤ b.β * (b.β * b.N) := by positivity
    nlinarith
  change |b.α + b.β| ≤ 1/2 * |1 / b.P| at hsm
  rw [abs_of_pos (by linarith), abs_of_pos (by positivity)] at hsm
  have h₃ := mul_le_mul_of_nonneg_right hsm hP₀.le
  have e : 1/2 * (1 / b.P) * b.P = 1/2 := by field_simp
  rw [e] at h₃
  have h₄ := mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) hP₀.le
  change (_ : ℝ) * b.P ≤ 1
  linarith

end WindowShort
