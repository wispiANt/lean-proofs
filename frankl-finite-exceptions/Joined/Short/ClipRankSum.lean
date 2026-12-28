module

public import Joined.Short.ClipCompare
public import Joined.Short.ClipWeights
public import Joined.Short.LowerBound

@[expose] public section

/-! §27.1(c): the rank sum on the clip of X1. -/

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowShort

variable {s : Sequence} {K : ℕ → ℕ} {c₁ : ℝ} {S : ℕ → ℝ} {M L : ℕ → ℕ}

/-- `α ~ β` or `α + β = O(1/K)`: the slopes on the scale `𝖡₂`. -/
theorem slope_balance (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ i, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      (b.α + b.β) * (S i)^2 ≤ C * budgetTwo b (S i) ∧
        |b.β - b.α| * (S i)^2 ≤ η * budgetTwo b (S i) := by
  rcases hA.2.2.2 with h | ⟨_, C, hC, h⟩
  · refine ⟨3, by norm_num, fun η hη => ?_⟩
    let θ := min (1/2) (η / 2)
    have hθ : 0 < θ := by positivity
    filter_upwards [Metric.tendsto_nhds.mp h θ hθ,
      basic_rates hs hc₁ hP hA hS hSH one_pos] with i h hR
    let b := Split.pure (s.params i) (K i)
    have hα : 0 < b.α := hR.alpha
    have hβ : 0 < b.β := hR.beta
    change dist (b.α / b.β) 1 < θ at h
    rw [Real.dist_eq, div_sub_one hβ.ne', abs_div, abs_of_pos hβ, div_lt_iff₀ hβ] at h
    have h₁ : θ * b.β ≤ 1 / 2 * b.β := mul_le_mul_of_nonneg_right (min_le_left _ _) hβ.le
    have h₂ : b.β ≤ 2 * b.α := by linarith [(abs_lt.mp h).1]
    have h₃ : |b.β - b.α| ≤ η * b.α := by
      rw [abs_sub_comm]
      have : θ * b.β ≤ η / 2 * (2 * b.α) :=
        mul_le_mul (min_le_right _ _) h₂ hβ.le (by positivity)
      linarith
    have hs₂ : 0 ≤ (S i)^2 := sq_nonneg _
    change (b.α + b.β) * (S i)^2 ≤ 3 * (1 + b.α * (S i)^2) ∧
      |b.β - b.α| * (S i)^2 ≤ η * (1 + b.α * (S i)^2)
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right h₂ hs₂]
    · nlinarith [mul_le_mul_of_nonneg_right h₃ hs₂]
  · refine ⟨C, hC, fun η hη => ?_⟩
    let θ := min 1 (η / C)
    have hθ : 0 < θ := by positivity
    filter_upwards [h, basic_rates hs hc₁ hP hA hS hSH hθ,
      hA.1.eventually_ge_atTop 1] with i h hR hK
    let b := Split.pure (s.params i) (K i)
    have hα : 0 < b.α := hR.alpha
    have hβ : 0 < b.β := hR.beta
    have hK₀ : (0 : ℝ) < b.K := by exact_mod_cast hK
    change |b.α + b.β| ≤ C * |1 / (b.K : ℝ)| at h
    rw [abs_of_pos (add_pos hα hβ), abs_of_pos (by positivity)] at h
    have hsq : (S i)^2 ≤ θ * b.K := hR.square_K
    have hs₂ : 0 ≤ (S i)^2 := sq_nonneg _
    have hB : 1 ≤ budgetTwo b (S i) := le_add_of_nonneg_right (by positivity)
    have h₁ : (b.α + b.β) * (S i)^2 ≤ C * θ := by
      refine (mul_le_mul h hsq hs₂ (by positivity)).trans (le_of_eq ?_)
      field_simp
    have h₂ : C * θ ≤ η := by
      have := mul_le_mul_of_nonneg_left (min_le_right 1 (η / C)) hC.le
      exact this.trans (le_of_eq (by field_simp))
    have h₃ : C * θ ≤ C := mul_le_of_le_one_right hC.le (min_le_left _ _)
    have h₄ : |b.β - b.α| * (S i)^2 ≤ (b.α + b.β) * (S i)^2 := by
      refine mul_le_mul_of_nonneg_right ?_ hs₂
      rw [abs_le]; constructor <;> linarith
    constructor
    · nlinarith
    · nlinarith

/-- Moments up to the fourth on the scale `S`. -/
theorem lower_moments (h : FourthMoment s K S M L) (hS : ∀ i, 1 ≤ S i) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ i in atTop, ∀ k : ℕ, k ≤ 4 →
      expectation (univ : Finset (ChainOrders (Split.pure (s.params i) (K i)))) (fun o =>
        |(familyCutoff _ (s.family i) (M i) (L i) o : ℝ)|^k) ≤ H * (S i)^k := by
  obtain ⟨F, hF, h⟩ := h
  refine ⟨1 + F, by linarith, ?_⟩
  filter_upwards [h] with i h k hk
  let b := Split.pure (s.params i) (K i)
  have hS₀ : 0 < S i := lt_of_lt_of_le one_pos (hS i)
  have hpt (t : ℝ) : |t|^k ≤ (S i)^k * 1 + (S i)^k / (S i)^4 * t^4 := by
    have hx : 0 ≤ |t| / S i := by positivity
    have h₁ : (|t| / S i)^k ≤ 1 + (|t| / S i)^4 := by
      rcases le_total (|t| / S i) 1 with h | h
      · linarith [pow_le_one₀ (n := k) hx h, pow_nonneg hx 4]
      · linarith [pow_le_pow_right₀ h hk]
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (S i)^k by positivity)
    rw [div_pow, div_pow, mul_add] at h₂
    have e₁ : (S i)^k * (|t|^k / (S i)^k) = |t|^k := by field_simp
    have e₂ : |t|^4 = t^4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    rw [e₁, e₂] at h₂
    exact h₂.trans (le_of_eq (by ring))
  have h₁ : expectation (univ : Finset (ChainOrders b)) (fun _ => (1 : ℝ)) = 1 := by
    unfold expectation
    rw [sum_const, nsmul_eq_mul, mul_one, div_self]
    exact_mod_cast univ_nonempty.card_pos.ne'
  refine (expectation_mono' fun o _ => hpt _).trans ?_
  rw [expectation_add', expectation_mul', expectation_mul', h₁]
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ (S i)^k / (S i)^4 by positivity)
  have e : (S i)^k / (S i)^4 * (F * (S i)^4) = F * (S i)^k := by field_simp
  linarith

set_option maxHeartbeats 1000000 in
/-- **(27.1).** On a clip `M = o(1/H)` whose upper tail is `o(𝖡₂ W₀)` the rejections from `-M` on
have mass at most `(P E ψ(T/P) + α E T² + o(𝖡₂)) W₀`. -/
theorem clip_rank_sum_missing (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ i, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (hM : ∀ i, 1 ≤ M i) (hLM : ∀ᶠ i in atTop, L i ≤ M i)
    (hMH : Tendsto (fun i => (M i : ℝ) * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (h4 : FourthMoment s K S M L)
    (hU : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, let b := Split.pure (s.params i) (K i)
      b.upper (s.family i) (L i) ≤ ε * (budgetTwo b (S i) * b.W 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      let T (o : ChainOrders b) : ℝ := familyCutoff b (s.family i) (M i) (L i) o
      b.lowerMissing (s.family i) (M i) / b.W 0 ≤ b.P * expectation (univ : Finset (ChainOrders b)) (fun o => psi b.cStar (T o / b.P)) +
        b.α * expectation (univ : Finset (ChainOrders b)) (fun o => (T o)^2) +
        ε * budgetTwo b (S i) := by
  intro ε hε
  obtain ⟨C₁, hC₁, hbal⟩ := slope_balance hs hc₁ hP hA hS hSH
  obtain ⟨F, hF₀, hW⟩ := clip_weight_expansion hs hc₁ hP hA hM hMH
  obtain ⟨H, hH, hT⟩ := lower_moments h4 hS
  let Y := 2 * H + H + F * (H * (2 + 3 * C₁)) + 1
  have hY : 0 < Y := by positivity
  let η := min 1 (ε / Y)
  have hη : 0 < η := by positivity
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηY : Y * η ≤ ε := by
    have := mul_le_mul_of_nonneg_left (min_le_right 1 (ε / Y)) hY.le
    exact this.trans (le_of_eq (by field_simp))
  have hEll := (log_odds_rate hs hP hA).eventually
    (gt_mem_nhds (show (1 : ℝ) < 1 + η by linarith))
  filter_upwards [hbal η hη, hW, hT, hEll, hU η hη, hLM, clip_feasible hs hc₁ hP hA hM hMH,
    cStar_bounds hs hc₁ hA, (central_scale hs hP hA).2,
    basic_rates hs hc₁ hP hA hS hSH hη] with i hbal hW hT hEll hU hLM hFe hSt hSc hR
  let b := Split.pure (s.params i) (K i)
  obtain ⟨hρS, hdiff⟩ := hbal
  obtain ⟨hm, hKd, _, hFe⟩ := hFe
  change b.m ≤ (s.params i).n at hm
  change b.K ≤ (s.params i).d at hKd
  let B := budgetTwo b (S i)
  change (b.α + b.β) * (S i)^2 ≤ C₁ * B at hρS
  change |b.β - b.α| * (S i)^2 ≤ η * B at hdiff
  change b.upper (s.family i) (L i) ≤ η * (B * b.W 0) at hU
  have hα : 0 < b.α := hR.alpha
  have hβ : 0 < b.β := hR.beta
  have hρ : 0 < b.α + b.β := add_pos hα hβ
  have hl₀ : 0 ≤ b.ell := hSc.2.1
  have hP₀ : 0 < b.P := hSc.2.2.1
  have hw0 : 0 < b.W 0 := hSc.2.2.2.1
  have hP₂ : b.P ^ 2 = b.K := Real.sq_sqrt (Nat.cast_nonneg _)
  have hK₀ : (0 : ℝ) < b.K := by rw [← hP₂]; positivity
  have hS₁ := hS i
  have hαS : b.α * (S i)^2 ≤ B := by change _ ≤ 1 + b.α * (S i)^2; linarith
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hell : b.ell ≤ (1 + η) * (b.α + b.β) := ((div_lt_iff₀ hρ).mp hEll).le
  let X : Finset (ChainOrders b) := univ
  let T : ChainOrders b → ℤ := familyCutoff b (s.family i) (M i) (L i)
  let m (k : ℕ) := expectation X (fun o => |(T o : ℝ)|^k)
  have hTk (k : ℕ) (hk : k ≤ 4) : m k ≤ H * (S i)^k := hT k hk
  have hm₀ (k : ℕ) : 0 ≤ m k :=
    div_nonneg (sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)
  have hcmp := clip_comparison_missing (b := b) (D := s.family i) (M := M i) (L := L i) hm hKd
    (hs.1 i).2.2.2.2.1 (fun Z hZ => mem_slice.mpr ((hs.1 i).2.2.2.2.2.1.1 Z hZ)) (by
      refine le_trans (le_of_eq ?_) ((hs.1 i).2.2.2.2.2.2 (K i) hm)
      unfold block
      congr 1
      refine filter_congr fun Z _ => ?_
      change (prefixCount (width (s.params i) (K i)) Z : ℤ) - (K i : ℕ) ≤ 0 ↔ _
      omega) (fun j h₁ h₂ => hFe j (abs_le.mpr ⟨by exact_mod_cast h₁, by
        exact_mod_cast h₂.trans (by exact_mod_cast hLM)⟩))
  let ψ (o : ChainOrders b) := psi b.cStar ((T o : ℝ) / b.P)
  change b.lowerMissing (s.family i) (M i) ≤ expectation X (fun o => signedSum b.W (T o)) + b.upper (s.family i) (L i) at hcmp
  have hup : expectation X (fun o => signedSum b.W (T o)) ≤ b.W 0 *
      (b.P * expectation X ψ + b.ell / 2 * (m 2 + m 1) +
        F * (expectation X fun o => summedError b |(T o : ℝ)|)) := by
    dsimp only [m]
    rw [← expectation_add, ← expectation_const_mul, ← expectation_const_mul,
      ← expectation_const_mul, ← expectation_add, ← expectation_add, ← expectation_const_mul]
    refine expectation_mono _ fun o _ => ?_
    have hTM : |(T o : ℝ)| ≤ M i := by
      obtain ⟨h₁, h₂⟩ := familyCutoff_bounds (b := b) (D := s.family i) (M := M i) (L := L i) o
      exact abs_le.mpr ⟨by exact_mod_cast h₁, by exact_mod_cast h₂.trans (by exact_mod_cast hLM)⟩
    have := signed_weight_le hw0 hP₀ hSt.1 hl₀ hρ.le hF₀.le (fun j hj => (hW j hj).2) hTM
    rw [← sq_abs (T o : ℝ)] at this
    rwa [pow_one]
  have herr : (expectation X fun o => summedError b |(T o : ℝ)|) ≤ H * (2 + 3 * C₁) * (η * B) := by
    have e : (expectation X fun o => summedError b |(T o : ℝ)|) =
        1 / b.K * m 2 + 1 / (b.K : ℝ)^2 * m 4 + (b.α + b.β) / b.K * m 3 +
        (b.α + b.β)^2 * m 3 + (b.α + b.β) / b.K * m 4 := by
      simp only [m, ← expectation_const_mul, ← expectation_add]
      congr 1; funext o; unfold summedError; ring
    rw [e]
    refine le_trans ?_ (error_arithmetic (H := H) hK₀ hρ.le hS₁ hH.le hη hη₁ hB hC₁
      hR.square_K hρS hR.slope)
    have m₂ := hTk 2 (by norm_num)
    have m₃ := hTk 3 (by norm_num)
    have m₄ := hTk 4 (by norm_num)
    calc
      _ ≤ 1 / b.K * (H * (S i)^2) + 1 / (b.K : ℝ)^2 * (H * (S i)^4) +
        (b.α + b.β) / b.K * (H * (S i)^3) + (b.α + b.β)^2 * (H * (S i)^3) +
        (b.α + b.β) / b.K * (H * (S i)^4) := by gcongr
      _ = _ := by ring
  have hmain : b.ell / 2 * m 2 ≤ b.α * m 2 + 2 * H * (η * B) := by
    have t₁ : b.ell / 2 ≤ b.α + η * b.α + |b.β - b.α| := by
      have h₁ : (1 + η) * (b.α + b.β) / 2 = b.α + η * b.α + (1 + η) / 2 * (b.β - b.α) := by ring
      have h₂ : (1 + η) / 2 * (b.β - b.α) ≤ 1 * |b.β - b.α| :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
      linarith
    have t₂ := mul_le_mul_of_nonneg_right t₁ (hm₀ 2)
    have t₃ : b.α * m 2 ≤ H * B := by
      have := mul_le_mul_of_nonneg_left (hTk 2 (by norm_num)) hα.le
      have h' := mul_le_mul_of_nonneg_left hαS hH.le
      linarith
    have t₄ : |b.β - b.α| * m 2 ≤ H * (η * B) := by
      have := mul_le_mul_of_nonneg_left (hTk 2 (by norm_num)) (abs_nonneg (b.β - b.α))
      have h' := mul_le_mul_of_nonneg_left hdiff hH.le
      linarith
    have t₅ := mul_le_mul_of_nonneg_left t₃ hη.le
    linarith
  have hfirst : b.ell / 2 * m 1 ≤ H * (η * B) := by
    have k₁ : (b.α + b.β) * S i ≤ η := hR.slope
    have k₂ : b.ell / 2 ≤ b.α + b.β := by
      have : (1 + η) * (b.α + b.β) ≤ 2 * (b.α + b.β) :=
        mul_le_mul_of_nonneg_right (by linarith) hρ.le
      linarith
    calc
      _ ≤ (b.α + b.β) * (H * (S i)^1) := mul_le_mul k₂ (hTk 1 (by norm_num)) (hm₀ 1) hρ.le
      _ = H * ((b.α + b.β) * S i) := by ring
      _ ≤ H * (η * B) := mul_le_mul_of_nonneg_left (k₁.trans (le_mul_of_one_le_right hη.le hB)) hH.le
  have hall : b.lowerMissing (s.family i) (M i) ≤ b.W 0 * (b.P * expectation X ψ + b.ell / 2 * (m 2 + m 1) +
      F * (expectation X fun o => summedError b |(T o : ℝ)|) + η * B) := by linarith
  have hdiv := (div_le_iff₀' hw0).mpr hall
  have herr' := mul_le_mul_of_nonneg_left herr hF₀.le
  have hfin : Y * (η * B) ≤ ε * B := by
    have := mul_le_mul_of_nonneg_right hηY (show 0 ≤ B by linarith)
    linarith
  have e2 : m 2 = expectation X (fun o => (T o : ℝ)^2) := by simp only [m, sq_abs]
  change b.lowerMissing (s.family i) (M i) / b.W 0 ≤ b.P * expectation X ψ + b.α * expectation X (fun o => (T o : ℝ)^2) + ε * B
  rw [← e2]
  dsimp only [Y] at hfin
  linarith

/-- **(27.1), lower part.** The rejections below the clip only help. -/
theorem clip_rank_sum (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ i, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (hM : ∀ i, 1 ≤ M i) (hLM : ∀ᶠ i in atTop, L i ≤ M i)
    (hMH : Tendsto (fun i => (M i : ℝ) * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (h4 : FourthMoment s K S M L)
    (hU : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, let b := Split.pure (s.params i) (K i)
      b.upper (s.family i) (L i) ≤ ε * (budgetTwo b (S i) * b.W 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      let T (o : ChainOrders b) : ℝ := familyCutoff b (s.family i) (M i) (L i) o
      0 ≤ b.P * expectation (univ : Finset (ChainOrders b)) (fun o => psi b.cStar (T o / b.P)) +
        b.α * expectation (univ : Finset (ChainOrders b)) (fun o => (T o)^2) +
        ε * budgetTwo b (S i) := by
  intro ε hε
  filter_upwards [clip_rank_sum_missing hs hc₁ hP hA hS hSH hM hLM hMH h4 hU ε hε] with i h
  refine le_trans (div_nonneg (lowerMissing_nonneg _ _ _) ?_) h
  unfold Split.W; positivity

end WindowShort
