module

public import Joined.Cases.Statements
public import Joined.Short.ClipRankSum
public import Joined.Short.ClipWeights
public import Joined.Short.Join
public import Joined.Short.Projection

@[expose] public section

/-! Steps shared by both cases: the linear projection, its mean, and the lower bound of the
mean by the computation of (27.1) with `φ` replaced by `1`. -/

open Finset Filter Window WindowRanks WindowShort
open scoped Topology BigOperators

namespace WindowCases

theorem psi_sub_self_le {γ : ℝ} (hγ : 0 ≤ γ) (t : ℝ) : |psi γ t - t| ≤ γ * |t|^3 := by
  have hc : Continuous fun x : ℝ => Real.exp (-(γ * x^2 / (1 + 1))) := by fun_prop
  have e : psi γ t - t = ∫ x in (0 : ℝ)..t, (Real.exp (-(γ * x^2 / (1 + 1))) - 1) := by
    unfold psi
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
    simp
  rw [e]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := γ * |t|^2)
    (f := fun x => Real.exp (-(γ * x^2 / (1 + 1))) - 1) fun x hx => by
      have hx' : |x| ≤ |t| := by
        rcases le_total 0 t with ht | ht
        · rw [Set.uIoc_of_le ht] at hx
          rw [abs_of_pos hx.1, abs_of_nonneg ht]; exact hx.2
        · rw [Set.uIoc_of_ge ht] at hx
          rw [abs_of_nonpos hx.2, abs_of_nonpos ht]; linarith [hx.1]
      have h₁ : x^2 ≤ |t|^2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx' 2
      have h₂ : 0 ≤ γ * x^2 / (1 + 1) := by positivity
      have h₃ := Real.add_one_le_exp (-(γ * x^2 / (1 + 1)))
      have h₄ : Real.exp (-(γ * x^2 / (1 + 1))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      have h₅ : γ * x^2 / (1 + 1) ≤ γ * x^2 := by
        have : 0 ≤ γ * x^2 := by positivity
        linarith
      have h₆ := mul_le_mul_of_nonneg_left h₁ hγ
      linarith
  rw [Real.norm_eq_abs, sub_zero] at h
  exact h.trans (le_of_eq (by ring))

variable {s : Sequence} {K : ℕ → ℕ} {c₁ : ℝ} {S : ℕ → ℝ} {M L : ℕ → ℕ} {μ : ℕ → ℝ}
  {c : (i : ℕ) → Fin (s.params i).n → ℝ}

/-- A linear projection of every clipped cutoff, with its constant term. -/
theorem exists_projection (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hM : ∀ i, 1 ≤ M i) (hLM : ∀ᶠ i in atTop, L i ≤ M i)
    (hMP : LittleO (fun i => (M i : ℝ)) fun i => (Split.pure (s.params i) (K i)).P)
    (hMH : Tendsto (fun i => (M i : ℝ) * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0)) :
    ∃ (μ : ℕ → ℝ) (c : (i : ℕ) → Fin (s.params i).n → ℝ),
      (cutoffSequence s K M L μ c).Projected ∧
      ∀ᶠ i in atTop, μ i = expectation
        (univ : Finset (ChainOrders (Split.pure (s.params i) (K i))))
        (fun o => (familyCutoff _ (s.family i) (M i) (L i) o : ℝ)) := by
  have h : ∀ᶠ i in atTop, ∃ (m : ℝ) (d : Fin (s.params i).n → ℝ),
      (familyTests (Split.pure (s.params i) (K i)) (s.family i) (M i) (L i)).Projected m d ∧
      m = expectation (univ : Finset (ChainOrders (Split.pure (s.params i) (K i))))
        (fun o => (familyCutoff _ (s.family i) (M i) (L i) o : ℝ)) := by
    have hV := cutoffSequence_valid (μ := fun _ => 0) (c := fun _ _ => 0) hs hc₁ hP hA hM hLM
      hMP hMH
    have hV' : ∀ᶠ i in atTop, (familyTests (Split.pure (s.params i) (K i)) (s.family i)
      (M i) (L i)).Valid := hV.2.2.2.2
    filter_upwards [hV', hP, sampling_fractions hs hc₁ hP hA (S := fun i => (M i : ℝ))
      (Eventually.of_forall fun i => by exact_mod_cast hM i) hMH] with i hv hPi hf
    obtain ⟨_, hK₂, hg₂, _, _, hKm, hgN, _⟩ := hf
    obtain ⟨m, d, hp⟩ := exists_projected hv hPi.2.le hK₂ hg₂ hKm hgN
    refine ⟨m, d, hp, ?_⟩
    let b := Split.pure (s.params i) (K i)
    have hz := (private_central_score_moments _ hv hPi.2.le hK₂ hg₂ hKm hgN d hp.1).1
    have h₀ := hp.2.1
    rw [familyTests_average] at hz
    have h₀' : expectation (univ : Finset (ChainOrders b)) (fun o =>
        (familyCutoff b (s.family i) (M i) (L i) o : ℝ) - m -
          score d ((chainOfOrders o).row 0)) = 0 :=
      (familyTests_average_cutoff (D := s.family i) (M := M i) (L := L i)
        fun o t => (t : ℝ) - m - score d ((chainOfOrders o).row 0)).symm.trans h₀
    have h₁ : expectation (univ : Finset (ChainOrders b)) (fun _ => (1 : ℝ)) = 1 := by
      unfold expectation
      rw [sum_const, nsmul_eq_mul, mul_one, div_self]
      exact_mod_cast univ_nonempty.card_pos.ne'
    have e : (fun o : ChainOrders b => (familyCutoff b (s.family i) (M i) (L i) o : ℝ) - m -
          score d ((chainOfOrders o).row 0)) = fun o =>
        (familyCutoff b (s.family i) (M i) (L i) o : ℝ) +
          ((-m) * 1 + (-1) * score d ((chainOfOrders o).row 0)) := by funext o; ring
    rw [e, expectation_add', expectation_add', expectation_mul', expectation_mul', h₁, hz] at h₀'
    change m = expectation (univ : Finset (ChainOrders b)) _
    linarith
  classical
  refine ⟨fun i => if h : ∃ (m : ℝ) (d : Fin (s.params i).n → ℝ),
      (familyTests (Split.pure (s.params i) (K i)) (s.family i) (M i) (L i)).Projected m d ∧
      m = expectation (univ : Finset (ChainOrders (Split.pure (s.params i) (K i))))
        (fun o => (familyCutoff _ (s.family i) (M i) (L i) o : ℝ)) then h.choose else 0,
    fun i => if h : ∃ (m : ℝ) (d : Fin (s.params i).n → ℝ),
      (familyTests (Split.pure (s.params i) (K i)) (s.family i) (M i) (L i)).Projected m d ∧
      m = expectation (univ : Finset (ChainOrders (Split.pure (s.params i) (K i))))
        (fun o => (familyCutoff _ (s.family i) (M i) (L i) o : ℝ))
      then h.choose_spec.choose else fun _ => 0, ?_, ?_⟩
  · filter_upwards [h] with i hi
    simp only [cutoffSequence, dif_pos hi]
    exact hi.choose_spec.choose_spec.1
  · filter_upwards [h] with i hi
    simp only [dif_pos hi]
    exact hi.choose_spec.choose_spec.2

/-- The lower bound of the mean when `S³ / K = o(𝖡₂)`. -/
theorem mean_lower_direct (hs : s.Base) (hc₁ : 0 < c₁) (hP : PureWidths s K)
    (hA : AssumptionA s K c₁) (hS : ∀ i, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (hM : ∀ i, 1 ≤ M i) (hLM : ∀ᶠ i in atTop, L i ≤ M i)
    (hMH : Tendsto (fun i => (M i : ℝ) * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0))
    (h4 : FourthMoment s K S M L)
    (hU : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, let b := Split.pure (s.params i) (K i)
      b.upper (s.family i) (L i) ≤ ε * (budgetTwo b (S i) * b.W 0))
    (hQ : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      (S i)^3 / K i ≤ ε * budgetTwo (Split.pure (s.params i) (K i)) (S i))
    (hμ : ∀ᶠ i in atTop, μ i = expectation
      (univ : Finset (ChainOrders (Split.pure (s.params i) (K i))))
      (fun o => (familyCutoff _ (s.family i) (M i) (L i) o : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      0 ≤ μ i + b.α * expectation (univ : Finset (ChainOrders b)) (fun o =>
        (familyCutoff b (s.family i) (M i) (L i) o : ℝ)^2) + ε * budgetTwo b (S i) := by
  intro ε hε
  obtain ⟨F, hF, hT⟩ := lower_moments h4 hS
  let G := 2 * (1 + 1 / c₁)
  have hG : 0 < G := by positivity
  filter_upwards [clip_rank_sum hs hc₁ hP hA hS hSH hM hLM hMH h4 hU (ε/2) (by positivity), hμ,
    hT, hQ (ε / (2 * (G * F))) (by positivity), cStar_bounds hs hc₁ hA,
    hA.1.eventually_ge_atTop 1] with i h₁ hμ hT hQ hc hK
  intro b
  let T (o : ChainOrders b) : ℝ := familyCutoff b (s.family i) (M i) (L i) o
  have hK₀ : (0 : ℝ) < K i := by exact_mod_cast hK
  have hP₀ : 0 < b.P := Real.sqrt_pos.mpr hK₀
  have hP₂ : b.P^2 = K i := Real.sq_sqrt hK₀.le
  have hpt (t : ℝ) : b.P * psi b.cStar (t / b.P) ≤ t + G / K i * |t|^3 := by
    have h := (abs_le.mp (psi_sub_self_le hc.1 (t / b.P))).2
    have h' := mul_le_mul_of_nonneg_left h hP₀.le
    have e : b.P * (b.cStar * |t / b.P|^3) = b.cStar / K i * |t|^3 := by
      rw [abs_div, abs_of_pos hP₀, ← hP₂]; field_simp
    have e' : b.P * (psi b.cStar (t / b.P) - t / b.P) = b.P * psi b.cStar (t / b.P) - t := by
      field_simp
    rw [e, e'] at h'
    have : b.cStar / K i * |t|^3 ≤ G / K i * |t|^3 := by gcongr; exact hc.2
    linarith
  have hav : b.P * expectation (univ : Finset (ChainOrders b)) (fun o => psi b.cStar (T o / b.P)) ≤
      μ i + ε / 2 * budgetTwo b (S i) := by
    rw [← expectation_mul']
    refine (expectation_mono' fun o _ => hpt (T o)).trans ?_
    rw [expectation_add', expectation_mul', hμ]
    have h₃ := hT 3 (by norm_num)
    have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ G / K i by positivity)
    have h₅ := mul_le_mul_of_nonneg_left hQ (show 0 ≤ G * F by positivity)
    have e₁ : G / K i * (F * (S i)^3) = G * F * ((S i)^3 / K i) := by ring
    have e₂ : G * F * (ε / (2 * (G * F)) * budgetTwo b (S i)) = ε / 2 * budgetTwo b (S i) := by
      field_simp
    rw [e₁] at h₄
    rw [e₂] at h₅
    exact add_le_add le_rfl (h₄.trans h₅)
  have h₁' : 0 ≤ b.P * expectation (univ : Finset (ChainOrders b))
      (fun o => psi b.cStar (T o / b.P)) + b.α * expectation (univ : Finset (ChainOrders b))
      (fun o => (T o)^2) + ε / 2 * budgetTwo b (S i) := h₁
  change 0 ≤ μ i + b.α * expectation (univ : Finset (ChainOrders b)) (fun o => (T o)^2) +
    ε * budgetTwo b (S i)
  linarith

/-- The fourth moment from the twelfth. Proof of `WindowShort.fourth_of_twelfth`, with the one
field it uses as hypothesis. -/
theorem fourth_of_twelfth' (hS : ∀ i, 1 ≤ S i) (h : ∃ F : ℝ, 0 < F ∧ ∀ᶠ i in atTop,
    let b := Split.pure (s.params i) (K i)
    expectation (univ : Finset (ChainOrders b)) (fun o =>
      |(familyCutoff b (s.family i) (M i) (L i) o : ℝ)|^12) ≤ F * (S i)^12) :
    FourthMoment s K S M L := by
  obtain ⟨F, hF, h⟩ := h
  refine ⟨1 + F, by linarith, ?_⟩
  filter_upwards [h] with i h
  let b := Split.pure (s.params i) (K i)
  have hS₀ : 0 < S i := lt_of_lt_of_le one_pos (hS i)
  have hpt (t : ℝ) : t^4 ≤ (S i)^4 * 1 + 1 / (S i)^8 * |t|^12 := by
    have hx : 0 ≤ |t| / S i := by positivity
    have h₁ : (|t| / S i)^4 ≤ 1 + (|t| / S i)^12 := by
      rcases le_total (|t| / S i) 1 with h | h
      · linarith [pow_le_one₀ (n := 4) hx h, pow_nonneg hx 12]
      · linarith [pow_le_pow_right₀ h (show 4 ≤ 12 by norm_num)]
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (S i)^4 by positivity)
    have e₁ : (S i)^4 * (|t| / S i)^4 = t^4 := by
      rw [div_pow, ← abs_pow, abs_of_nonneg (show 0 ≤ t^4 by positivity)]; field_simp
    rw [e₁] at h₂
    exact h₂.trans (le_of_eq (by field_simp))
  have h₁ : expectation (univ : Finset (ChainOrders b)) (fun _ => (1 : ℝ)) = 1 := by
    unfold expectation
    rw [sum_const, nsmul_eq_mul, mul_one, div_self]
    exact_mod_cast univ_nonempty.card_pos.ne'
  refine (expectation_mono' fun o _ => hpt _).trans ?_
  rw [expectation_add', expectation_mul', expectation_mul', h₁]
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 / (S i)^8 by positivity)
  have e : 1 / (S i)^8 * (F * (S i)^12) = F * (S i)^4 := by field_simp
  linarith

/-- The merger gain is nonnegative. -/
theorem gain_nonneg {a : Parameters} (b : Split a) (D : Family a.n) (M L : ℕ) :
    0 ≤ mergerGain (familyTests b D M L) := by
  classical
  unfold mergerGain
  refine sum_nonneg fun z _ => ?_
  refine div_nonneg (sum_nonneg fun A _ => ?_) (Nat.cast_nonneg _)
  have h (x : Prop) [Decidable x] (y : Prop) [Decidable y] (w : Prop) [Decidable w] :
      0 ≤ (if x then (0 : ℝ) else if y then 1 else if w then 1 else 0) ∧
        (if x then (0 : ℝ) else if y then 1 else if w then 1 else 0) ≤ 1 := by
    split_ifs <;> norm_num
  have h₀ : 0 ≤ aggregateTrialPass (familyTests b D M L) z A ∧
      aggregateTrialPass (familyTests b D M L) z A ≤ 1 := by
    unfold aggregateTrialPass
    constructor
    · refine div_nonneg (sum_nonneg fun o _ => ?_) (Nat.cast_nonneg _)
      change 0 ≤ ∑ u : Fin 1, ∑ v : Fin 1, _
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [familyTests, one_mul]
      exact (h _ _ _).1
    · refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
      refine (sum_le_card_nsmul _ _ (1 : ℝ) fun o _ => ?_).trans (by simp)
      change ∑ u : Fin 1, ∑ v : Fin 1, _ ≤ (1 : ℝ)
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [familyTests, one_mul]
      exact (h _ _ _).2
  exact mul_nonneg h₀.1 (sub_nonneg.mpr h₀.2)

end WindowCases
