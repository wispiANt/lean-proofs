module

public import Joined.Short.FirstCase

@[expose] public section

/-! Rates and second moment for the second case of Lemma 28.1. -/

open Finset Filter Window WindowRanks LastTools
open scoped Topology BigOperators

namespace WindowShort

variable {s : Sequence} {K : ℕ → ℕ} {c₁ : ℝ} {S : ℕ → ℝ} {M L : ℕ → ℕ} {μ : ℕ → ℝ}
  {c : (i : ℕ) → Fin (s.params i).n → ℝ}

/-- Exact sizes of the parts, and the small quantities of §28. -/
structure Rates {a : Parameters} (b : Split a) (S θ : ℝ) : Prop where
  r_pos : 8 ≤ (a.r : ℝ)
  alpha : 0 < b.α
  beta : 0 < b.β
  inside : (a.r : ℝ) * b.K = (1 - b.α) * b.m
  outside : (a.r : ℝ) * b.g = (1 + b.β) * b.N
  holes : (a.t : ℝ) = b.α * b.m
  repeats : (a.t : ℝ) + (a.u.toNat : ℝ) = b.β * b.N
  slope : (b.α + b.β) * S ≤ θ
  small : b.α + b.β ≤ θ
  square_K : S^2 ≤ θ * b.K
  square_g : S^2 ≤ θ * b.g
  m_pos : (0 : ℝ) < b.m
  N_pos : (0 : ℝ) < b.N

theorem basic_rates (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ i, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ i in atTop, Rates (Split.pure (s.params i) (K i)) (S i) θ := by
  have hL := (log_odds_rate hs hP hA).eventually
    (lt_mem_nhds (show (1/2 : ℝ) < 1 by norm_num))
  let η := min (θ / 2) (min 1 (min θ (θ * c₁)))
  have hη : 0 < η := by positivity
  filter_upwards [hL, hP, hA.2.1, pure_width_rates_pos hs hP, hA.1.eventually_ge_atTop 1,
    hSH.eventually (gt_mem_nhds hη), hA.2.2.1.eventually (gt_mem_nhds hθ),
    hs.2.1.eventually_ge_atTop 8] with i hL hPi hg hrt hK₁ hη' hab hr8
  let b := Split.pure (s.params i) (K i)
  let r : ℝ := (s.params i).r
  have hα : 0 < b.α := hrt.1
  have hβ : 0 < b.β := hrt.2
  change b.α + b.β < θ at hab
  change S i * b.H < η at hη'
  change c₁ * (b.K : ℝ) ≤ b.g at hg
  have hSi := hS i
  have hS₀ : 0 < S i := by linarith
  have hK₀ : (0 : ℝ) < b.K := by exact_mod_cast hK₁
  have hPp : 0 < b.P := Real.sqrt_pos.mpr hK₀
  have hP₂ : b.P^2 = b.K := Real.sq_sqrt hK₀.le
  have h₁ : 1/2 < b.ell / (b.α + b.β) := hL
  rw [lt_div_iff₀ (add_pos hα hβ)] at h₁
  have hell : 0 < b.ell := by linarith
  have h₂ : b.ell ≤ b.H := le_add_of_nonneg_right (by positivity)
  have hm₀ : (0 : ℝ) < b.m := by
    exact_mod_cast Nat.add_pos_left (hs.1 i).1.2.1 ((s.params i).r * K i)
  have hN₀ : (0 : ℝ) < b.N := by exact_mod_cast Nat.sub_pos_of_lt hPi.2
  have hmα : r * b.K = (1 - b.α) * b.m := by
    unfold Split.α Split.a; field_simp; ring
  have hNβ : r * b.g = (1 + b.β) * b.N := by
    unfold Split.β Split.e; field_simp; ring
  have hSK : (S i)^2 ≤ η * b.K := by
    have h₁ : 1 ≤ b.P * b.H := by
      have : 1 / b.P ≤ b.H := le_add_of_nonneg_left hell.le
      rwa [div_le_iff₀ hPp, mul_comm] at this
    have h₂ : S i ≤ η * b.P := by
      calc
        S i ≤ S i * (b.P * b.H) := le_mul_of_one_le_right hS₀.le h₁
        _ = (S i * b.H) * b.P := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hη'.le hPp.le
    have h₃ : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    calc
      _ ≤ (η * b.P)^2 := pow_le_pow_left₀ hS₀.le h₂ 2
      _ = η * (η * b.K) := by rw [mul_pow, hP₂]; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) h₃
  have hη₃ : η ≤ θ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη₄ : η ≤ θ * c₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmt : (b.m : ℝ) = (s.params i).t + r * b.K := by
    change ((width (s.params i) (K i) : ℕ) : ℝ) = _
    unfold width; push_cast; rfl
  have hu : ((s.params i).u.toNat : ℝ) = r * (s.params i).d - (s.params i).n := by
    have h := Int.toNat_of_nonneg (hs.1 i).2.2.1
    have : (((s.params i).u.toNat : ℤ) : ℝ) = ((s.params i).u : ℝ) := by exact_mod_cast h
    rw [show ((s.params i).u.toNat : ℝ) = (((s.params i).u.toNat : ℤ) : ℝ) by push_cast; rfl, this]
    unfold Parameters.u; push_cast; rfl
  have hgd : (b.g : ℝ) = (s.params i).d - b.K := by
    change ((((s.params i).d - K i : ℕ)) : ℝ) = _
    rw [Nat.cast_sub hPi.1]; rfl
  have hNn : (b.N : ℝ) = (s.params i).n - b.m := by
    exact Nat.cast_sub hPi.2.le
  refine ⟨by exact_mod_cast hr8, hα, hβ, hmα, hNβ, by linarith, ?_, ?_, hab.le, ?_, ?_, hm₀, hN₀⟩
  · rw [hu]
    have : r * b.g = r * (s.params i).d - r * b.K := by rw [hgd]; ring
    linarith
  · have h₃ : b.α + b.β ≤ 2 * b.H := by linarith
    have h₄ : η ≤ θ / 2 := min_le_left _ _
    calc
      _ ≤ 2 * b.H * S i := mul_le_mul_of_nonneg_right h₃ hS₀.le
      _ = 2 * (S i * b.H) := by ring
      _ ≤ θ := by linarith
  · exact hSK.trans (mul_le_mul_of_nonneg_right hη₃ hK₀.le)
  · calc
      _ ≤ θ * c₁ * b.K := hSK.trans (mul_le_mul_of_nonneg_right hη₄ hK₀.le)
      _ = θ * (c₁ * b.K) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg hθ.le

/-- If `α S² ≥ c₀`, the two rates agree and dominate `1 / K` and `1 / g`. -/
theorem second_rates (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ i, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    {F : Filter ℕ} (hF : F ≤ atTop) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hbig : ∀ᶠ i in F, c₀ ≤ (Split.pure (s.params i) (K i)).α * (S i)^2)
    {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ i in F, let b := Split.pure (s.params i) (K i)
      |b.β - b.α| ≤ θ * b.α ∧ 1 ≤ θ * b.α * b.K ∧ 1 ≤ θ * b.α * b.g := by
  have hbK (θ : ℝ) (hθ : 0 < θ) : ∀ᶠ i in F, let b := Split.pure (s.params i) (K i)
      1 ≤ θ * b.α * b.K ∧ 1 ≤ θ * b.α * b.g := by
    filter_upwards [hF (basic_rates hs hc₁ hP hA hS hSH (mul_pos hθ hc₀)), hbig] with i h hbig
    let b := Split.pure (s.params i) (K i)
    have hα : 0 < b.α := h.alpha
    have conv {k : ℝ} (hk : (S i)^2 ≤ θ * c₀ * k) : 1 ≤ θ * b.α * k := by
      have h₁ := mul_le_mul_of_nonneg_left hk hα.le
      have h₂ : c₀ * 1 ≤ c₀ * (θ * b.α * k) := by
        change c₀ ≤ b.α * (S i)^2 at hbig
        linarith
      exact le_of_mul_le_mul_left h₂ hc₀
    exact ⟨conv h.square_K, conv h.square_g⟩
  rcases hA.2.2.2 with hratio | ⟨_, B, hB, hBig⟩
  · have hr := Metric.tendsto_nhds.mp hratio (min (1 / 2) (θ / 2)) (by positivity)
    filter_upwards [hbK θ hθ, hF hr, hF (basic_rates hs hc₁ hP hA hS hSH hθ)] with i h hr hR
    refine ⟨?_, h⟩
    let b := Split.pure (s.params i) (K i)
    have hα : 0 < b.α := hR.alpha
    have hβ : 0 < b.β := hR.beta
    have h : |b.α / b.β - 1| < min (1 / 2) (θ / 2) := by simpa [Real.dist_eq] using hr
    have h' (t : ℝ) (ht : min (1 / 2) (θ / 2) ≤ t) : |b.β - b.α| ≤ t * b.β := by
      have h := h.trans_le ht
      rw [div_sub_one hβ.ne', abs_div, abs_of_pos hβ, div_lt_iff₀ hβ, abs_sub_comm] at h
      exact h.le
    have h₁ := (abs_le.mp (h' _ (min_le_left _ _))).2
    have h₂ : b.β ≤ 2 * b.α := by linarith
    calc
      _ ≤ θ / 2 * b.β := h' _ (min_le_right _ _)
      _ ≤ θ / 2 * (2 * b.α) := by gcongr
      _ = _ := by ring
  · filter_upwards [hbK (1 / (2 * B)) (by positivity), hF hBig,
      hF (basic_rates hs hc₁ hP hA hS hSH hθ)] with i h hBig hR
    exfalso
    let b := Split.pure (s.params i) (K i)
    have hα : 0 < b.α := hR.alpha
    have hβ : 0 < b.β := hR.beta
    have h₁ : 1 ≤ 1 / (2 * B) * b.α * b.K := h.1
    change |b.α + b.β| ≤ B * |1 / (b.K : ℝ)| at hBig
    have hK₀ : (0 : ℝ) < b.K := by
      by_contra hcon
      have : (b.K : ℝ) = 0 := le_antisymm (not_lt.mp hcon) (Nat.cast_nonneg _)
      rw [this, mul_zero] at h₁; linarith
    rw [abs_of_pos (add_pos hα hβ), abs_of_pos (by positivity), mul_one_div,
      le_div_iff₀ hK₀] at hBig
    have h₂ : 2 * B ≤ b.α * b.K := by
      have := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2 * B by positivity)
      have e : 2 * B * (1 / (2 * B) * b.α * b.K) = b.α * b.K := by field_simp
      rw [e] at this; linarith
    nlinarith

/-- The exact sampling fractions in the second moment of a centred score. -/
theorem row_square_sharp {a : Parameters} {b : Split a} (hm : b.m ≤ a.n) (hK₂ : 2 ≤ b.K)
    (hg₂ : 2 ≤ b.g) (hK : b.K ≤ b.m) (hg : b.g ≤ b.N) {c : Fin a.n → ℝ}
    (hc : CenteredOnParts b c) {ρ : ℝ} (hρ₁ : (b.K : ℝ) / b.m ≤ ρ) (hρ₂ : (b.g : ℝ) / b.N ≤ ρ) :
    expectation (univ : Finset (ChainOrders b)) (fun o =>
      (score c ((chainOfOrders o).row 0))^2) ≤ ρ * ∑ x, (c x)^2 := by
  obtain ⟨hI, hO⟩ := hc
  rw [← sum_insideCoeff hm] at hI
  rw [compl_eq_univ_sdiff, ← sum_outsideCoeff hm] at hO
  have e₃ : ((b.K : ℤ) + 0).toNat = b.K := by omega
  have e₄ : ((b.g : ℤ) - 0).toNat = b.g := by omega
  let U (e : Equiv.Perm (Fin b.m)) := score (insideCoeff hm c) (orderedPrefix e b.K)
  let V (e : Equiv.Perm (Fin b.N)) := score (outsideCoeff hm c) (orderedPrefix e b.g)
  have hU₂ : (𝔼 e, (U e)^2) ≤ _ := prefix_square hK₂ hK hI
  have hV₂ : (𝔼 e, (V e)^2) ≤ _ := prefix_square hg₂ hg hO
  have hU : (𝔼 e, U e) = 0 := prefix_mean_zero hK hI
  have he : (fun o : ChainOrders b => (score c ((chainOfOrders o).row 0))^2) = fun o =>
      ((U o.1)^2 + (V o.2)^2) + 2 * (U o.1 * V o.2) := by
    funext o
    rw [chain_score hm, e₃, e₄]
    change (U o.1 + V o.2)^2 = _
    ring
  rw [he, expectation_add', expectation_add', expectation_mul', chain_expectation_mul U V, hU,
    expectation_fst (fun e => (U e)^2), expectation_snd (fun e => (V e)^2), sum_sq_parts hm]
  have p₁ : 0 ≤ ∑ x, (insideCoeff hm c x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have p₂ : 0 ≤ ∑ x, (outsideCoeff hm c x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have := hU₂.trans (mul_le_mul_of_nonneg_right hρ₁ p₁)
  have := hV₂.trans (mul_le_mul_of_nonneg_right hρ₂ p₂)
  linarith

set_option maxHeartbeats 800000 in
/-- `E T² ≤ (r⁻¹ ∑ c²)(1 + o(1)) + o(S²)`. -/
theorem cutoff_second (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ i, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (h : LinearCutoff s K S M L μ c) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∀ᶠ i in atTop, let b := Split.pure (s.params i) (K i)
      expectation (univ : Finset (ChainOrders b)) (fun o =>
        (familyCutoff b (s.family i) (M i) (L i) o : ℝ)^2) ≤
        (1 + 3 * η) * ((∑ x, (c i x)^2) / (s.params i).r) + η * (S i)^2 := by
  let ε := η^2 / 8
  have hε : 0 < ε := by positivity
  have hε₁ : ε ≤ 1 := by dsimp only [ε]; nlinarith
  filter_upwards [hP, h.centred, h.mean ε hε, h.residual ε hε,
    basic_rates hs hc₁ hP hA hS hSH hη,
    sampling_fractions hs hc₁ hP hA (Eventually.of_forall hS) hSH] with i hPi hcen hmean hres hR hfr
  let b := Split.pure (s.params i) (K i)
  let r : ℝ := (s.params i).r
  obtain ⟨hr₀, hK₂, hg₂, hm₀, hN₀, hK, hg, _, _, _, _⟩ := hfr
  change 0 < r at hr₀
  have hα : 0 < b.α := hR.alpha
  have hβ : 0 < b.β := hR.beta
  have hab : b.α + b.β ≤ η := hR.small
  have hin : r * b.K = (1 - b.α) * b.m := hR.inside
  have hout : r * b.g = (1 + b.β) * b.N := hR.outside
  have hm' : (0 : ℝ) < b.m := hR.m_pos
  have hN' : (0 : ℝ) < b.N := hR.N_pos
  have hρ₁ : (b.K : ℝ) / b.m ≤ (1 + η) / r := by
    rw [div_le_div_iff₀ hm' hr₀, mul_comm, hin]; gcongr; linarith
  have hρ₂ : (b.g : ℝ) / b.N ≤ (1 + η) / r := by
    rw [div_le_div_iff₀ hN' hr₀, mul_comm, hout]; gcongr; linarith
  have hZ := row_square_sharp (b := b) hPi.2.le hK₂ hg₂ hK hg hcen hρ₁ hρ₂
  let Q := ∑ x, (c i x)^2
  have hQ : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  let R (o : ChainOrders b) := (familyCutoff b (s.family i) (M i) (L i) o : ℝ) - μ i -
    score (c i) ((chainOfOrders o).row 0)
  have hpt (o : ChainOrders b) : (familyCutoff b (s.family i) (M i) (L i) o : ℝ)^2 ≤
      ((1 + η) * (score (c i) ((chainOfOrders o).row 0))^2 + 4 / η * (R o)^2) +
        4 / η * (μ i)^2 * 1 := by
    have e : (familyCutoff b (s.family i) (M i) (L i) o : ℝ) =
        score (c i) ((chainOfOrders o).row 0) + (R o + μ i) := by dsimp only [R]; ring
    rw [e]
    set z := score (c i) ((chainOfOrders o).row 0)
    set u := R o + μ i
    have h₁ : (z + u)^2 ≤ (1 + η) * z^2 + 2 / η * u^2 := by
      have e : (1 + η) * z^2 + 2 / η * u^2 - (z + u)^2 =
          (η * z - u)^2 / η + (1 - η) * u^2 / η := by field_simp; ring
      have : 0 ≤ (η * z - u)^2 / η + (1 - η) * u^2 / η :=
        add_nonneg (by positivity)
          (div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hη.le)
      linarith
    have h₂ : u^2 ≤ 2 * (R o)^2 + 2 * (μ i)^2 := by
      dsimp only [u]; nlinarith [sq_nonneg (R o - μ i)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2 / η by positivity)
    have e₂ : 2 / η * (2 * (R o)^2 + 2 * (μ i)^2) = 4 / η * (R o)^2 + 4 / η * (μ i)^2 * 1 := by ring
    linarith
  have h₁ : expectation (univ : Finset (ChainOrders b)) (fun _ => (1 : ℝ)) = 1 := by
    unfold expectation
    rw [sum_const, nsmul_eq_mul, mul_one, div_self]
    exact_mod_cast univ_nonempty.card_pos.ne'
  refine (expectation_mono' fun o _ => hpt o).trans ?_
  rw [expectation_add', expectation_add', expectation_mul', expectation_mul', expectation_mul', h₁]
  have k₁ := mul_le_mul_of_nonneg_left hZ (show 0 ≤ 1 + η by linarith)
  have hres' : expectation (univ : Finset (ChainOrders b)) (fun o => (R o)^2) ≤ ε * (S i)^2 := hres
  have k₂ := mul_le_mul_of_nonneg_left hres' (show 0 ≤ 4 / η by positivity)
  have hμ : (μ i)^2 ≤ ε * (S i)^2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hmean 2
    rw [sq_abs, mul_pow] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
  have k₃ := mul_le_mul_of_nonneg_left hμ (show 0 ≤ 4 / η by positivity)
  have e₁ : 4 / η * (ε * (S i)^2) = η / 2 * (S i)^2 := by dsimp only [ε]; field_simp; ring
  rw [e₁] at k₂ k₃
  have k₄ : (1 + η) * ((1 + η) / r * Q) ≤ (1 + 3 * η) * (Q / r) := by
    have e : (1 + η) * ((1 + η) / r * Q) = (1 + η)^2 * (Q / r) := by ring
    have h₂ : (1 + η)^2 ≤ 1 + 3 * η := by nlinarith only [hη, hη₁]
    rw [e]; exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  linarith

end WindowShort
