module

public import Joined.Cases.Statements
public import Joined.Short.Contraction
public import Joined.Short.CurvatureClip

@[expose] public section

/-! §27.1(b)–(d) for one clip of the range: the bound of `|m₁|`, the contraction, and the lower
bound of the mean, from the estimate 27.1(a) of the cubic budget. -/

open Filter Finset Window WindowRanks WindowTree WindowCases
open scoped BigOperators Topology

namespace WindowShort

variable {c₁ δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}

/-- `𝖣₁ = 1 + |m₁| + q^{1-J} M d_L`. -/
noncomputable def budgetD (s : Sequence) (K : ℕ → ℕ) (μ : ℕ → ℝ) (J q : ℕ) (L : ℕ → ℕ) (i : ℕ) : ℝ :=
  1 + |μ i| + treeDelta (Split.pure (s.params i) (K i)) (s.family i) J q (L i)

/-- The statement of **27.1(a)** on every clip of the range with exponent `ε`. -/
def CubicEstimate (s : Sequence) (K : ℕ → ℕ) (S : ℕ → ℝ) (ε κ : ℝ) : Prop :=
  ∀ J q : ℕ, 8 ≤ J → 1000 * J < q → ∀ L : ℕ → ℕ, (∀ i, 1 ≤ L i) →
    (∀ᶠ i in atTop, ClipRange s K S ε κ i (L i)) →
    ∀ (μ : ℕ → ℝ) (c : (i : ℕ) → Fin (s.params i).n → ℝ),
      (cutoffSequence s K (fun i => 4 * q * L i) L μ c).Projected →
      (∀ᶠ i in atTop, μ i = expectation
        (univ : Finset (ChainOrders (Split.pure (s.params i) (K i))))
        (fun o => (familyCutoff _ (s.family i) (4 * q * L i) (L i) o : ℝ))) →
      LittleO (curvatureCubicBudget (cutoffSequence s K (fun i => 4 * q * L i) L μ c))
        (budgetD s K μ J q L)

theorem expectation_scale {Ω : Type*} (A : Finset Ω) (r : ℝ) (f : Ω → ℝ) :
    expectation A (fun o => r * f o) = r * expectation A f := by
  simp only [expectation, ← mul_sum, mul_div_assoc]

set_option maxHeartbeats 1000000 in
/-- The step for one clip. `F` bounds the second moment and does not depend on `J`, `q`, `L`. -/
theorem curvature_step (hc₁ : 0 < c₁) (hδ : δ₀ ∈ Set.Ioo 0 1) (h22 : Stmt_22_4 c₁ δ₀)
    (hset : TailSetting s K c₁ δ₀) (hcase : CurvatureCase δ₀ s K) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ₄ : ρ ≤ 1/4) (hsc : CurvatureScales s K (ShortWidth s δ₀ K) ρ) {ε : ℝ} (hε : 0 < ε)
    (hcub : CubicEstimate s K (ShortWidth s δ₀ K) ε (ρ / 11)) :
    ∃ F : ℝ, 0 < F ∧ ∀ J q : ℕ, 8 ≤ J → 1000 * J < q → ∀ L : ℕ → ℕ, (∀ i, 1 ≤ L i) →
      (∀ᶠ i in atTop, ClipRange s K (ShortWidth s δ₀ K) ε (ρ / 11) i (L i)) →
      let b i := Split.pure (s.params i) (K i)
      let S := ShortWidth s δ₀ K
      let T i := expectation (univ : Finset (ChainOrders (b i)))
        (fun o => (familyCutoff (b i) (s.family i) (4 * q * L i) (L i) o : ℝ))
      let T₂ i := expectation (univ : Finset (ChainOrders (b i)))
        (fun o => (familyCutoff (b i) (s.family i) (4 * q * L i) (L i) o : ℝ)^2)
      let δ i := treeDelta (b i) (s.family i) J q (L i)
      (∀ᶠ i in atTop, T₂ i ≤ F * (S i)^2) ∧
      (∀ᶠ i in atTop, |T i| ≤ (2 * F + 165) * (budgetTwo (b i) (S i) + δ i) ∧
        ((4 * q * L i : ℕ) : ℝ) * (b i).reject (s.family i) (2 * (4 * q * L i)) ≤
          2 * ((3 * F + 330) * (budgetTwo (b i) (S i) + δ i))) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
        0 ≤ T i + (b i).α * T₂ i + η * (budgetTwo (b i) (S i) + δ i) := by
  obtain ⟨F₁₂, C₀, hF₁₂, hC₀, hclip⟩ := curvature_clip hc₁ hδ h22 hset hcase hρ hρ₄ hsc hε
  refine ⟨1 + (1 + F₁₂), by positivity, ?_⟩
  intro J q hJ hq L hL₁ hL b S T T₂ δ
  have hs := hset.1
  have hP := hset.2.2.1
  have hA := hset.2.2.2.2.1
  let M i := 4 * q * L i
  have hq₁ : 1 ≤ q := by omega
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq₁
  have hS (i : ℕ) : 1 ≤ S i := shortWidth_pos s hδ.1.le K i
  have hM (i : ℕ) : 1 ≤ M i := (hL₁ i).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hLM (i : ℕ) : L i ≤ M i := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨hLt, hwide, hMH, hd, -, hU, h12⟩ := hclip q hq₁ L hL
  change Tendsto (fun i => (M i : ℝ) * (b i).H) atTop (𝓝 0) at hMH
  have hMP : LittleO (fun i => (M i : ℝ)) fun i => (b i).P :=
    scale_of_slope hs hP hA (fun i => by exact_mod_cast hM i) hMH
  obtain ⟨μ, c, hproj, hμ⟩ := exists_projection (L := L) hs hc₁ hP hA hM
    (Eventually.of_forall hLM) hMP hMH
  have hμT : ∀ᶠ i in atTop, μ i = T i := hμ
  have h2 : ∀ᶠ i in atTop, T₂ i ≤ (1 + (1 + F₁₂)) * (S i)^2 := by
    filter_upwards [h12] with i h
    have hS₀ : 0 < S i := lt_of_lt_of_le one_pos (hS i)
    have hpt (t : ℝ) : t^2 ≤ (S i)^2 * 1 + 1 / (S i)^10 * |t|^12 := by
      have hx : 0 ≤ |t| / S i := by positivity
      have h₁ : (|t| / S i)^2 ≤ 1 + (|t| / S i)^12 := by
        rcases le_total (|t| / S i) 1 with h | h
        · linarith [pow_le_one₀ (n := 2) hx h, pow_nonneg hx 12]
        · linarith [pow_le_pow_right₀ h (show 2 ≤ 12 by norm_num)]
      have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (S i)^2 by positivity)
      rw [← sq_abs t]
      calc |t|^2 = (S i)^2 * (|t| / S i)^2 := by field_simp
        _ ≤ _ := h₂
        _ = _ := by field_simp
    have h₃ : T₂ i ≤ (S i)^2 * 1 + 1 / (S i)^10 * (F₁₂ * (S i)^12) := by
      have hm : T₂ i ≤ expectation (univ : Finset (ChainOrders (b i))) (fun o =>
          (S i)^2 * 1 + 1 / (S i)^10 *
            |(familyCutoff (b i) (s.family i) (M i) (L i) o : ℝ)|^12) := by
        simp only [T₂, expectation]
        exact div_le_div_of_nonneg_right (sum_le_sum fun o _ => hpt _) (Nat.cast_nonneg _)
      refine hm.trans ?_
      rw [expectation_add, expectation_scale, expectation_scale]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left h (by positivity))
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [expectation, sum_const, nsmul_eq_mul, mul_one]
      exact div_self_le_one _
    refine h₃.trans (le_trans (le_of_eq ?_) (show (1 + F₁₂) * (S i)^2 ≤ _ by
      nlinarith [sq_nonneg (S i)]))
    field_simp
  have h4 : FourthMoment s K S M L := fourth_of_twelfth' hS ⟨F₁₂, hF₁₂, h12⟩
  have htree : ∀ᶠ i in atTop, T i + (cutoffSequence s K M L μ c).gain i / 3 ≤
      (J + 163) / q + 161 * δ i := clip_tree_bound hc₁ hset hJ hq hLt hMH hd
  have hδ₀ (i : ℕ) : 0 ≤ δ i := treeDelta_nonneg _ _ _ _ _
  have hJq : ((J : ℝ) + 163) / q ≤ 1 := by
    rw [div_le_one hq₀]
    have : (1000 : ℝ) * J < q := by exact_mod_cast hq
    have : (8 : ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  let D := budgetD s K μ J q L
  have hD₁ (i : ℕ) : 1 + |μ i| + δ i = D i := rfl
  have hD₀ (i : ℕ) : 1 ≤ D i := by linarith [hD₁ i, abs_nonneg (μ i), hδ₀ i]
  let B i := 484 * D i
  have hB : ∀ᶠ i in atTop, 1 + |μ i| + (cutoffSequence s K M L μ c).gain i ≤ B i := by
    filter_upwards [htree, hμT] with i h hm
    rw [← hm] at h
    have := neg_abs_le (μ i)
    change _ ≤ 484 * D i
    rw [← hD₁]
    linarith [hδ₀ i, abs_nonneg (μ i)]
  have hBabs (i : ℕ) : |B i| = 484 * D i := abs_of_nonneg (by linarith [hD₀ i])
  have hB₁ (i : ℕ) : 1 ≤ |B i| := by rw [hBabs]; linarith [hD₀ i]
  have hQ : LittleO (curvatureCubicBudget (cutoffSequence s K M L μ c)) B := by
    intro η hη
    filter_upwards [hcub J q hJ hq L hL₁ hL μ c hproj hμ η hη] with i h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hη.le)
    rw [hBabs]
    change |D i| ≤ _
    rw [abs_of_nonneg (by linarith [hD₀ i])]
    linarith [hD₀ i]
  have hMK : LittleO (fun i => (M i : ℝ)^2 / K i) B := by
    intro η hη
    filter_upwards [hMP (min 1 η) (by positivity), (central_scale hs hP hA).2,
      hA.1.eventually_ge_atTop 1] with i h hsc hK
    have hK₀ : (0 : ℝ) < K i := by exact_mod_cast hK
    have hP₀ : 0 < (b i).P := hsc.2.2.1
    have hP₂ : (b i).P^2 = K i := Real.sq_sqrt hK₀.le
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hP₀] at h
    rw [abs_of_nonneg (by positivity)]
    have h₁ : (M i : ℝ)^2 / K i ≤ η := by
      rw [div_le_iff₀ hK₀, ← hP₂]
      calc (M i : ℝ)^2 ≤ (min 1 η * (b i).P)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
        _ = min 1 η * (min 1 η * (b i).P^2) := by ring
        _ ≤ 1 * (η * (b i).P^2) := by
          gcongr
          · exact min_le_left _ _
          · exact min_le_right _ _
        _ = _ := one_mul _
    exact h₁.trans (le_mul_of_one_le_right hη.le (hB₁ i))
  have hSM : ∀ᶠ i in atTop, S i ≤ M i := (hwide 1).mono fun i h => by
    have : (L i : ℝ) ≤ M i := by exact_mod_cast hLM i
    linarith
  have hδM (i : ℕ) : δ i ≤ M i := by
    have hr : (b i).reject (s.family i) (L i) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast card_le_card sdiff_subset) (Nat.cast_nonneg _)
    have hQ₁ : (1 : ℝ) ≤ (q : ℝ)^(J - 1) := one_le_pow₀ (by exact_mod_cast hq₁)
    change (M i : ℝ) * (b i).reject (s.family i) (L i) / (q : ℝ)^(J - 1) ≤ M i
    rw [div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left (hr.trans hQ₁) (Nat.cast_nonneg _)
  let F := 1 + (1 + F₁₂)
  have hF : 0 < F := by positivity
  have hTS : ∀ᶠ i in atTop, |T i| ≤ (1 + F) * S i := by
    filter_upwards [h2] with i h
    have hS₀ : 0 < S i := lt_of_lt_of_le one_pos (hS i)
    have h₁ : |T i| ≤ expectation (univ : Finset (ChainOrders (b i))) (fun o =>
        S i * 1 + 1 / S i * (familyCutoff (b i) (s.family i) (M i) (L i) o : ℝ)^2) := by
      simp only [T, expectation]
      rw [abs_div, Nat.abs_cast]
      refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun o _ => ?_)) (Nat.cast_nonneg _)
      generalize (familyCutoff (b i) (s.family i) (M i) (L i) o : ℝ) = t
      have : |t| = S i * (|t| / S i) := by field_simp
      have h₂ : S i * 1 + 1 / S i * t^2 = S i * (1 + (|t| / S i)^2) := by
        rw [div_pow, sq_abs]; field_simp
      rw [h₂, this]
      refine mul_le_mul_of_nonneg_left ?_ hS₀.le
      rw [← this]
      nlinarith [sq_nonneg (|t| / S i - 1), abs_nonneg t, div_nonneg (abs_nonneg t) hS₀.le]
    refine h₁.trans ?_
    rw [expectation_add, expectation_scale, expectation_scale]
    have h₂ : expectation (univ : Finset (ChainOrders (b i))) (fun _ => (1 : ℝ)) ≤ 1 := by
      simp only [expectation, sum_const, nsmul_eq_mul, mul_one]
      exact div_self_le_one _
    have h₃ := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 / S i by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₂ hS₀.le
    have e : 1 / S i * (F * (S i)^2) = F * S i := by field_simp
    change 1 / S i * T₂ i ≤ 1 / S i * (F * (S i)^2) at h₃
    rw [e] at h₃
    change S i * _ + 1 / S i * T₂ i ≤ _
    linarith
  have hBM : BigO B fun i => (M i : ℝ) := by
    refine ⟨484 * (3 + F), by positivity, ?_⟩
    filter_upwards [hTS, hSM, hμT] with i h₁ h₂ h₃
    have hM' : (1 : ℝ) ≤ M i := by exact_mod_cast hM i
    rw [hBabs, abs_of_nonneg (Nat.cast_nonneg _), ← hD₁, h₃]
    have := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1 + F by positivity)
    nlinarith [hδM i]
  have hmain := clip_mean_missing hs hc₁ hP hA hS (by
      simpa only [mul_comm] using width_slope hc₁ hδ hset) hM (Eventually.of_forall hLM) hMP
    (curvature_rates hset hcase) h4 hU hproj hB hQ hMK hBM
  have hcon := rejection_contraction (L := L) (S := S) (μ := μ) (δ := δ) (B := B) (C₂ := 162)
    (A := 484) hs hc₁ hP hA hS hM hMH hF (by norm_num) (by norm_num) hδ₀ h2
    (Eventually.of_forall fun i => (hBabs i).le) (by
      filter_upwards [htree, hμT, hsc] with i h hm hs'
      have hb : 1 ≤ budgetTwo (b i) (S i) := hs'.2.2.2.2.1
      have hg : 0 ≤ (cutoffSequence s K M L μ c).gain i := gain_nonneg _ _ _ _
      rw [hm]
      change T i ≤ 162 * (budgetTwo (b i) (S i) + δ i)
      linarith [hδ₀ i]) hmain
  refine ⟨h2, ?_, ?_⟩
  · filter_upwards [hcon, hμT] with i h hm
    rw [hm] at h
    refine ⟨h.1.trans (le_of_eq (by simp only [F]; ring)), h.2.trans (le_of_eq (by
      simp only [F]; ring))⟩
  · intro η hη
    let C := 1 + 484 * (2 * F + 166)
    have hC : 0 < C := by positivity
    filter_upwards [hmain (η / C) (by positivity), hcon, hμT, hsc, (central_scale hs hP hA).2]
      with i h h' hm hs' hc
    have hb : 1 ≤ budgetTwo (b i) (S i) := hs'.2.2.2.2.1
    have hW : 0 < (b i).W 0 := hc.2.2.2.1
    have h₀ : 0 ≤ (b i).lowerMissing (s.family i) (M i) / (b i).W 0 :=
      div_nonneg (lowerMissing_nonneg _ _ _) hW.le
    have h₁ : budgetTwo (b i) (S i) + |B i| ≤ C * (budgetTwo (b i) (S i) + δ i) := by
      rw [hBabs, ← hD₁]
      have := h'.1
      have hx := hδ₀ i
      simp only [C]
      linarith
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ η / C by positivity)
    have e : η / C * (C * (budgetTwo (b i) (S i) + δ i)) =
        η * (budgetTwo (b i) (S i) + δ i) := by field_simp
    rw [e] at h₂
    have h₃ := h₀.trans h
    rw [hm] at h₃
    change 0 ≤ T i + (b i).α * T₂ i + η / C * (budgetTwo (b i) (S i) + |B i|) at h₃
    linarith

end WindowShort
